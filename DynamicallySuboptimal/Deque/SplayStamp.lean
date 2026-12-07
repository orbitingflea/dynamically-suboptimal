import DynamicallySuboptimal.Deque.Splay

/-!
# Date and tie accounting for endpoint splay steps

Every visited vertex receives the time of the operation. Of the two surviving
ancestors in a zig-zig, the grandparent has only untouched proper descendants.
A Boolean flag records which surviving ancestors can still have a descendant
from the same operation.
-/

namespace DynamicallySuboptimal.Deque.Splay

open DynamicallySuboptimal.BST

variable {α β : Type*}

structure Entry (α : Type*) where
  key : α
  date : ℕ
  eligible : Bool
deriving Repr, DecidableEq

def Entry.stamp (now : ℕ) (eligible : Bool) (e : Entry α) : Entry α :=
  { e with date := now, eligible := eligible }

def MinSpine.stampedAfter (s : MinSpine (Entry α)) (now : ℕ) : BinaryTree (Entry α) :=
  rebuild (Entry.stamp now true) (Entry.stamp now false) s.right s.frames

/-- Number of live flags available to pay for subsequent tied touches. -/
def potential : BinaryTree (Entry α) → ℕ
  | .nil => 0
  | .node a l r => a.eligible.toNat + potential l + potential r

def pathFlags (p : List (Entry α)) : ℕ :=
  (p.map fun e => e.eligible.toNat).sum

private def hanging : List (Frame (Entry α)) → ℕ
  | [] => 0
  | (_,r) :: fs => potential r + hanging fs

@[simp] theorem potential_mirror (t : BinaryTree (Entry α)) : potential (mirror t) = potential t := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [mirror, potential, hl, hr]; omega

private theorem potential_plug (t : BinaryTree (Entry α)) (fs : List (Frame (Entry α))) :
    potential (plug t fs) = potential t + pathFlags (fs.map Prod.fst) + hanging fs := by
  induction fs generalizing t with
  | nil => simp [plug, pathFlags, hanging]
  | cons f fs ih =>
    rcases f with ⟨a,r⟩
    simp [plug, ih, potential, pathFlags, hanging]
    omega

private theorem potential_rebuild (now : ℕ) (t : BinaryTree (Entry α)) (fs : List (Frame (Entry α))) :
    potential (rebuild (Entry.stamp now true) (Entry.stamp now false) t fs) =
      potential t + hanging fs + (fs.length + 1) / 2 := by
  induction t, fs using rebuild.induct (Entry.stamp now true) (Entry.stamp now false) with
  | case1 t => simp [rebuild, hanging]
  | case2 t a r => simp [rebuild, hanging, potential, Entry.stamp]; omega
  | case3 t a r b s fs ih =>
    simp only [rebuild]
    rw [ih]
    simp [potential, Entry.stamp, hanging]
    omega

/-- Exact potential balance on a deletion. At most half the path can supply
new flags, and every old flag on the path is consumed. -/
theorem MinSpine.potential_balance (s : MinSpine (Entry α)) (now : ℕ) :
    potential (s.stampedAfter now) + pathFlags s.path =
      potential s.before + s.path.length / 2 := by
  simp only [MinSpine.stampedAfter, MinSpine.before, MinSpine.path, potential_rebuild,
    potential_plug, potential, List.length_cons, List.length_map]
  simp [pathFlags]
  omega

/-- Proper descendants are at most as recent as the root. A positive tie
requires the root still to have an eligible flag. -/
def Dominates (a z : Entry α) : Prop :=
  z.date ≤ a.date ∧ (0 < a.date → z.date = a.date → a.eligible = true)

def Valid : BinaryTree (Entry α) → Prop
  | .nil => True
  | .node a l r => Valid l ∧ Valid r ∧ ∀ z, z ∈ l ∨ z ∈ r → Dominates a z

def Older (now : ℕ) (t : BinaryTree (Entry α)) : Prop := ∀ z ∈ t, z.date < now

theorem older_mono {u v : ℕ} {t : BinaryTree (Entry α)} (hu : Older u t) (h : u ≤ v) : Older v t :=
  fun z hz => (hu z hz).trans_le h

theorem older_node_iff {t : ℕ} {a : Entry α} {l r : BinaryTree (Entry α)} :
    Older t (.node a l r) ↔ a.date < t ∧ Older t l ∧ Older t r := by
  simp only [Older, mem_node_iff]
  constructor
  · intro h
    exact ⟨h a (Or.inr (Or.inl rfl)), fun z hz => h z (Or.inl hz),
      fun z hz => h z (Or.inr (Or.inr hz))⟩
  · rintro ⟨ha,hl,hr⟩ z (hz | rfl | hz)
    · exact hl z hz
    · exact ha
    · exact hr z hz

@[simp] theorem older_mirror_iff {now : ℕ} (t : BinaryTree (Entry α)) :
    Older now (mirror t) ↔ Older now t := by
  change (∀ z ∈ inorder (mirror t), _) ↔ (∀ z ∈ inorder t, _)
  simp only [inorder_mirror, List.mem_reverse]

@[simp] theorem valid_mirror_iff (t : BinaryTree (Entry α)) : Valid (mirror t) ↔ Valid t := by
  induction t with
  | nil => rfl
  | node a l r hl hr =>
    simp only [mirror, Valid, hl, hr]
    have hm (z : Entry α) (v : BinaryTree (Entry α)) : z ∈ mirror v ↔ z ∈ v := by
      change z ∈ inorder (mirror v) ↔ z ∈ inorder v
      simp
    simp only [hm]
    grind

private theorem descendants_plug (P : BinaryTree α → Prop)
    (hl : ∀ {a : α} {l r : BinaryTree α}, P (.node a l r) → P l)
    (hr : ∀ {a : α} {l r : BinaryTree α}, P (.node a l r) → P r)
    (t : BinaryTree α) (fs : List (Frame α)) (h : P (plug t fs)) :
    P t ∧ ∀ f ∈ fs, P f.2 := by
  induction fs generalizing t with
  | nil => exact ⟨h, by simp⟩
  | cons f fs ih =>
    rcases f with ⟨a,r⟩
    obtain ⟨hnode, hfs⟩ := ih (.node a t r) h
    refine ⟨hl hnode, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hr hnode
    · exact hfs _ hp

private theorem parent_ready {now : ℕ} (a : Entry α) {l r : BinaryTree (Entry α)}
    (hl : Valid l ∧ Older (now+1) l) (hr : Valid r ∧ Older (now+1) r) :
    Valid (.node (a.stamp now true) l r) ∧ Older (now+1) (.node (a.stamp now true) l r) := by
  refine ⟨⟨hl.1, hr.1, ?_⟩, older_node_iff.mpr ⟨Nat.lt_succ_self _, hl.2, hr.2⟩⟩
  rintro z (hz | hz)
  · exact ⟨Nat.lt_succ_iff.mp (hl.2 z hz), by simp [Entry.stamp]⟩
  · exact ⟨Nat.lt_succ_iff.mp (hr.2 z hz), by simp [Entry.stamp]⟩

private theorem grandparent_ready {now : ℕ} (a : Entry α) {l r : BinaryTree (Entry α)}
    (hl : Valid l ∧ Older now l) (hr : Valid r ∧ Older now r) :
    Valid (.node (a.stamp now false) l r) ∧ Older (now+1) (.node (a.stamp now false) l r) := by
  refine ⟨⟨hl.1, hr.1, ?_⟩, older_node_iff.mpr ⟨Nat.lt_succ_self _,
    older_mono hl.2 (Nat.le_succ _), older_mono hr.2 (Nat.le_succ _)⟩⟩
  rintro z (hz | hz)
  · exact ⟨(hl.2 z hz).le, fun _ he => ((hl.2 z hz).ne he).elim⟩
  · exact ⟨(hr.2 z hz).le, fun _ he => ((hr.2 z hz).ne he).elim⟩

private theorem valid_rebuild (now : ℕ) (t : BinaryTree (Entry α)) (fs : List (Frame (Entry α)))
    (ht : Valid t ∧ Older (now + 1) t) (hfs : ∀ f ∈ fs, Valid f.2 ∧ Older now f.2) :
    let u := rebuild (Entry.stamp now true) (Entry.stamp now false) t fs
    Valid u ∧ Older (now + 1) u := by
  induction t, fs using rebuild.induct (Entry.stamp now true) (Entry.stamp now false) with
  | case1 t => exact ht
  | case2 t a r =>
    have hr := hfs (a,r) (by simp)
    exact parent_ready a ht ⟨hr.1, older_mono hr.2 (Nat.le_succ _)⟩
  | case3 t a r b s fs ih =>
    have hr := hfs (a,r) (by simp)
    have hs := hfs (b,s) (by simp)
    apply ih (parent_ready a ht (grandparent_ready b hr hs))
    exact fun f hf => hfs f (by simp [hf])

theorem MinSpine.valid_stampedAfter (s : MinSpine (Entry α)) (now : ℕ)
    (hv : Valid s.before) (ho : Older now s.before) :
    Valid (s.stampedAfter now) ∧ Older (now+1) (s.stampedAfter now) := by
  let P := fun t : BinaryTree (Entry α) => Valid t ∧ Older now t
  have hp := descendants_plug P
    (fun h => ⟨h.1.1, (older_node_iff.mp h.2).2.1⟩)
    (fun h => ⟨h.1.2.1, (older_node_iff.mp h.2).2.2⟩)
    (.node s.endpoint .nil s.right) s.frames ⟨hv,ho⟩
  apply valid_rebuild
  · exact ⟨hp.1.1.2.1, older_mono (older_node_iff.mp hp.1.2).2.2 (Nat.le_succ _)⟩
  · exact hp.2

end DynamicallySuboptimal.Deque.Splay
