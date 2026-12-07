import DynamicallySuboptimal.Splay.Splay

/-! # Last-visit dates on a splay tree

Positive equal-date edges retain the orientation of the after-tree which
created that date. A spine vertex can continue inwards along its arm or
end at an outward leaf. An after-tree leaf has only older descendants.
-/

namespace DynamicallySuboptimal.Traversal.Splay

open DynamicallySuboptimal.BST

variable {α : Type*}

def Role.next : Role → Bool → Option Role
  | .root, true => some .leftArm
  | .root, false => some .rightArm
  | .leftArm, true => some .leaf
  | .leftArm, false => some .leftArm
  | .rightArm, true => some .rightArm
  | .rightArm, false => some .leaf
  | .leaf, _ => none

def Role.edge (p : Role) (dir : Bool) (c : Role) : Prop := p.next dir = some c

/-- Inspect only the child root. -/
def Child (p : Entry α) (dir : Bool) : BinaryTree (Entry α) → Prop
  | .nil => True
  | .node c _ _ =>
    c.date ≤ p.date ∧ (0 < p.date → c.date = p.date → Role.edge p.role dir c.role)

def Valid : BinaryTree (Entry α) → Prop
  | .nil => True
  | .node p l r => Valid l ∧ Valid r ∧ Child p true l ∧ Child p false r

def Older (now : ℕ) (t : BinaryTree (Entry α)) := ∀ e ∈ t, e.date < now

theorem older_node_iff {now : ℕ} {a : Entry α} {l r : BinaryTree (Entry α)} :
    Older now (.node a l r) ↔ a.date < now ∧ Older now l ∧ Older now r := by
  simp only [Older, mem_node_iff]
  grind

theorem valid_child_dominates {p : Entry α} {dir : Bool} {t : BinaryTree (Entry α)}
    (hv : Valid t) (hc : Child p dir t) : ∀ e ∈ t, e.date ≤ p.date := by
  induction t generalizing p dir with
  | nil => simp
  | node a l r hl hr =>
    obtain ⟨vl,vr,cl,cr⟩ := hv
    obtain ⟨hle,_⟩ := hc
    intro e he
    rcases mem_node_iff.mp he with h | rfl | h
    · exact (hl vl cl _ h).trans hle
    · exact hle
    · exact (hr vr cr _ h).trans hle

theorem valid_child_tie {p e : Entry α} {dir : Bool} {t : BinaryTree (Entry α)}
    (hv : Valid t) (hc : Child p dir t) (he : e ∈ t)
    (hp : 0 < p.date) (ht : e.date = p.date) : p.eligible = true := by
  cases t with
  | nil => simp at he
  | node a l r =>
    have hle : e.date ≤ a.date := by
      rcases mem_node_iff.mp he with h | rfl | h
      · exact valid_child_dominates hv.1 hv.2.2.1 _ h
      · rfl
      · exact valid_child_dominates hv.2.1 hv.2.2.2 _ h
    obtain ⟨ha,hedge⟩ := hc
    have h := hedge hp (by omega)
    cases hrole : p.role <;> simp_all [Role.edge, Role.next, Entry.eligible, Role.eligible]

/-- Every off-path subtree retains any hereditary property of the original
tree. This is used for both date validity and the strict clock bound. -/
theorem plug_descendants (P : BinaryTree α → Prop)
    (left : ∀ {a : α} {l r : BinaryTree α}, P (.node a l r) → P l)
    (right : ∀ {a : α} {l r : BinaryTree α}, P (.node a l r) → P r)
    (t : BinaryTree α) (fs : List (Frame α)) (h : P (plug t fs)) :
    P t ∧ ∀ f ∈ fs, P f.other := by
  induction fs generalizing t with
  | nil => exact ⟨h, by simp⟩
  | cons f fs ih =>
    obtain ⟨hn,hs⟩ := ih (f.fill t) h
    rcases f with ⟨d,a,b⟩
    cases d <;> simp only [Frame.fill, Bool.false_eq_true, ite_false, ite_true] at hn <;>
      simp only [List.mem_cons, forall_eq_or_imp] <;> grind

/-- A partially assembled arm is valid, bounded by the current clock and,
if its root has the current date, has the specified role. A missing role
requires a strictly older root. -/
private def RootFits (now : ℕ) (tag : Option Role) : BinaryTree (Entry α) → Prop
  | .nil => True
  | .node a _ _ => a.date = now → tag = some a.role

private def Ready (now : ℕ) (tag : Option Role) (t : BinaryTree (Entry α)) :=
  Valid t ∧ Older (now + 1) t ∧ RootFits now tag t

private theorem ready_old (now : ℕ) (tag : Option Role) {t : BinaryTree (Entry α)}
    (h : Valid t ∧ Older now t) : Ready now tag t := by
  refine ⟨h.1, fun a ha => (h.2 _ ha).trans_le (Nat.le_succ _), ?_⟩
  cases t with
  | nil => trivial
  | node a l r =>
    intro he
    exact (Nat.ne_of_lt (older_node_iff.mp h.2).1 he).elim

private theorem child_ready (now : ℕ) (p : Entry α) (role : Role) (d : Bool)
    {t : BinaryTree (Entry α)} (h : Ready now (role.next d) t) : Child (p.stamp now role) d t := by
  cases t with
  | nil => trivial
  | node a l r => exact ⟨Nat.le_of_lt_succ (older_node_iff.mp h.2.1).1, fun _ he => h.2.2 he⟩

private theorem ready_node (now : ℕ) (p : Entry α) (role : Role) {l r : BinaryTree (Entry α)}
    (hl : Ready now (role.next true) l) (hr : Ready now (role.next false) r) :
    Ready now (some role) (.node (p.stamp now role) l r) := by
  exact ⟨⟨hl.1, hr.1, child_ready _ _ _ _ hl, child_ready _ _ _ _ hr⟩,
    older_node_iff.mpr ⟨Nat.lt_succ_self _, hl.2.1, hr.2.1⟩, fun _ => rfl⟩

private theorem ready_rebuild (now : ℕ) (x : Entry α) (l r : BinaryTree (Entry α))
    (fs : List (Frame (Entry α))) (hl : Ready now (some .leftArm) l)
    (hr : Ready now (some .rightArm) r) (hfs : ∀ f ∈ fs, Valid f.other ∧ Older now f.other) :
    Ready now (some .root) (rebuild (Entry.stamp now) x l r fs) := by
  induction l, r, fs using rebuild.induct (Entry.stamp now) with
  | case1 => exact ready_node now x .root hl hr
  | case2 l r p a =>
    exact ready_node now x .root hl
      (ready_node now p .rightArm hr (ready_old _ _ (hfs _ (List.mem_cons_self ..))))
  | case3 l r p a =>
    exact ready_node now x .root
      (ready_node now p .leftArm (ready_old _ _ (hfs _ (List.mem_cons_self ..))) hl) hr
  | case4 l r p a g b fs ih =>
    have ha := hfs _ (List.mem_cons_self ..)
    have hb := hfs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ih hl (ready_node now p .rightArm hr
      (ready_node now g .leaf (ready_old _ _ ha) (ready_old _ _ hb)))
      (fun f hf => hfs f (by simp [hf]))
  | case5 l r p a g b fs ih =>
    have ha := hfs _ (List.mem_cons_self ..)
    have hb := hfs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ih (ready_node now p .leftArm
      (ready_node now g .leaf (ready_old _ _ hb) (ready_old _ _ ha)) hl) hr
      (fun f hf => hfs f (by simp [hf]))
  | case6 l r p a g b fs ih =>
    have ha := hfs _ (List.mem_cons_self ..)
    have hb := hfs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ih (ready_node now g .leftArm (ready_old _ _ hb) hl)
      (ready_node now p .rightArm hr (ready_old _ _ ha))
      (fun f hf => hfs f (by simp [hf]))
  | case7 l r p a g b fs ih =>
    have ha := hfs _ (List.mem_cons_self ..)
    have hb := hfs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ih (ready_node now p .leftArm (ready_old _ _ ha) hl)
      (ready_node now g .rightArm hr (ready_old _ _ hb))
      (fun f hf => hfs f (by simp [hf]))

theorem Spine.valid_stampedAfter (s : Spine (Entry α)) (now : ℕ)
    (hv : Valid s.before) (ht : Older now s.before) :
    Valid (s.stampedAfter now) ∧ Older (now + 1) (s.stampedAfter now) := by
  obtain ⟨v,vf⟩ := plug_descendants Valid (fun h => h.1) (fun h => h.2.1) _ _ hv
  obtain ⟨o,ofr⟩ := plug_descendants (Older now)
    (fun h => (older_node_iff.mp h).2.1) (fun h => (older_node_iff.mp h).2.2) _ _ ht
  have h := ready_rebuild now s.focus s.left s.right s.frames
    (ready_old _ _ ⟨v.1,(older_node_iff.mp o).2.1⟩)
    (ready_old _ _ ⟨v.2.1,(older_node_iff.mp o).2.2⟩)
    (fun f hf => ⟨vf f hf, ofr f hf⟩)
  exact ⟨h.1,h.2.1⟩

/-- All initial dates vanish; no potential is initially available. -/
def initial (t : BinaryTree α) := t.map (fun x => (⟨x, 0, .leaf⟩ : Entry α))

theorem valid_initial (t : BinaryTree α) : Valid (initial t) ∧ Older 1 (initial t) := by
  induction t with
  | nil => exact ⟨trivial, by simp [initial, BinaryTree.map, Older]⟩
  | node a l r hl hr =>
    refine ⟨⟨hl.1,hr.1,?_,?_⟩, older_node_iff.mpr ⟨Nat.zero_lt_one,hl.2,hr.2⟩⟩
    · cases l <;> simp [BinaryTree.map, Child]
    · cases r <;> simp [BinaryTree.map, Child]

end DynamicallySuboptimal.Traversal.Splay
