import DynamicallySuboptimal.Splay.SplayExecution
import DynamicallySuboptimal.Splay.SplayStep

/-! # A bottom-up Splay split in one live component

Splaying moves the requested pivot to the root. Deleting that root yields two
ordered components. The dates in either child still describe visits in the
global history, including visits made before earlier components were split.
-/

namespace DynamicallySuboptimal.Split.Splay

open BST Snapshot DynamicallySuboptimal.Geometry Deque
open Traversal.Splay

variable {n : ℕ} {α : Type*}

/-- Splay the pivot and discard its new root. The charge can inspect the
successful search path and the number of elementary rotations executed. -/
def splitWithCost (charge : Spine (Fin n) → ℕ → ℕ) (t : BinaryTree (Fin n)) (x : Fin n) :
    BinaryTree (Fin n) × BinaryTree (Fin n) × ℕ :=
  match locate id x [] t with
  | none => (.nil, .nil, 0)
  | some s =>
    let (rotations, tree) := rotateUp (.node s.focus s.left s.right) s.frames
    match tree with
    | .nil => (.nil, .nil, 0)
    | .node _ l r => (l, r, charge s rotations)

/-- Split with a charge of one per visited path vertex, including the pivot. -/
def op (t : BinaryTree (Fin n)) (x : Fin n) : BinaryTree (Fin n) × BinaryTree (Fin n) × ℕ :=
  splitWithCost (fun s _ => s.path.length) t x

/-- A live component contains exactly its prescribed interval of keys. All
dates use the single clock and history shared by every component. -/
structure Component (H : History n) (now : ℕ) (dom : Fin n → Prop)
    (t : BinaryTree (Entry (Fin n))) : Prop where
  ordered : IsBST (t.map Entry.key)
  closed : ClosedInterval (t.map Entry.key)
  keys : ∀ y, y ∈ t.map Entry.key ↔ dom y
  valid : Valid t
  older : Older now t
  dates : ∀ e ∈ t, (e.date : ℤ) = colHeightBelow H e.key now

theorem Component.initial (T : BSTree n) :
    Component ∅ 1 (fun _ => True) (Traversal.Splay.initial T.tree) := by
  have he := initial_erase T.tree
  obtain ⟨hv, ho⟩ := valid_initial T.tree
  refine ⟨by rw [he]; exact T.isBST, ?_, ?_, hv, ho, initial_dates T.tree⟩
  · rw [he]
    exact fun _ _ _ _ y _ => T.mem y
  · rw [he]
    exact fun y => ⟨fun _ => trivial, fun _ => T.mem y⟩

variable {H : History n} {now : ℕ} {dom : Fin n → Prop} {t : BinaryTree (Entry (Fin n))}

private theorem key_mem {e : Entry (Fin n)} {u : BinaryTree (Entry (Fin n))} (he : e ∈ u) :
    e.key ∈ u.map Entry.key := by
  change e.key ∈ inorder _
  rw [Deque.Splay.inorder_map]
  exact List.mem_map_of_mem he

theorem Component.untouched (h : Component H now dom t) (hb : HistoryBelow H now)
    (marks : Finset (Fin n)) (sep : ∀ y ∈ marks, ¬dom y) :
    Component (addRow H marks now) (now + 1) dom t := by
  refine ⟨h.ordered, h.closed, h.keys, h.valid, fun e he => (h.older e he).trans_le (Nat.le_succ _), ?_⟩
  intro e he
  have hn : e.key ∉ marks := fun hm => sep e.key hm ((h.keys _).mp (key_mem he))
  rw [colHeightBelow_add_visit hb, ite_eq_right hn]
  exact h.dates e he

theorem rebuild_root (stamp : Role → α → α) (x : α) (l r : BinaryTree α)
    (fs : List (Frame α)) : ∃ l' r', rebuild stamp x l r fs = .node (stamp .root x) l' r' := by
  induction l, r, fs using rebuild.induct stamp <;> first | exact ⟨_, _, rfl⟩ | assumption

private theorem locate_of_mem {x : Fin n} (h : IsBST (t.map Entry.key)) (hx : x ∈ t.map Entry.key) :
    ∃ s, locate Entry.key x [] t = some s := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((searchPath?_isSome_iff_mem h x).2 hx)
  have eq := locate_searchPath Entry.key x [] t
  rw [hp] at eq
  cases hl : locate Entry.key x [] t with
  | none => simp [hl] at eq
  | some s => exact ⟨s, rfl⟩

private theorem split_child_keys {x : Fin n} {l r : BinaryTree (Fin n)}
    (ordered : IsBST (.node x l r)) (keys : ∀ y, y ∈ BinaryTree.node x l r ↔ dom y) :
    (∀ y, y ∈ l ↔ dom y ∧ y < x) ∧ (∀ y, y ∈ r ↔ dom y ∧ x < y) := by
  constructor
  · intro y
    refine ⟨fun hy => ⟨(keys y).mp (mem_node_iff.mpr (Or.inl hy)), ordered.lt_root_of_mem_left hy⟩, ?_⟩
    rintro ⟨hd, ht⟩
    rcases mem_node_iff.mp ((keys y).mpr hd) with h | rfl | h
    · exact h
    · exact (lt_irrefl _ ht).elim
    · exact (asymm ht (ordered.root_lt_of_mem_right h)).elim
  · intro y
    refine ⟨fun hy => ⟨(keys y).mp (mem_node_iff.mpr (Or.inr (Or.inr hy))), ordered.root_lt_of_mem_right hy⟩, ?_⟩
    rintro ⟨hd, ht⟩
    rcases mem_node_iff.mp ((keys y).mpr hd) with h | rfl | h
    · exact (asymm ht (ordered.lt_root_of_mem_left h)).elim
    · exact (lt_irrefl _ ht).elim
    · exact h

/-- The physical children, the visit count and both dated child invariants
are certified by the same search row. -/
theorem Component.step {x : Fin n} (h : Component H now dom t) (hb : HistoryBelow H now) (hx : dom x) :
    ∃ (row : MarkedRow n) (l r : BinaryTree (Entry (Fin n))), row.request = x ∧
      (∀ y ∈ row.marks, dom y) ∧
      op (t.map Entry.key) x = (l.map Entry.key, r.map Entry.key, row.marks.card) ∧
      RowFacts H now row ∧
      row.marks.card + 2 * (potential l + potential r) ≤ 2 * potential t + 32 * (1 + row.charged.card) ∧
      Component (addRow H row.marks now) (now+1) (fun y => dom y ∧ y < x) l ∧
      Component (addRow H row.marks now) (now+1) (fun y => dom y ∧ x < y) r := by
  obtain ⟨s, hl⟩ := locate_of_mem h.ordered ((h.keys x).mpr hx)
  have focus := locate_focus Entry.key x [] t hl
  have old : s.before = t := locate_before _ _ _ _ hl
  have keys := locate_map Entry.key x t []
  rw [List.map_nil, hl, Option.map_some] at keys
  have prev : (s.map Entry.key).before = t.map Entry.key := locate_before _ _ _ _ keys
  obtain ⟨l, r, shape⟩ := rebuild_root (Entry.stamp now) s.focus s.left s.right s.frames
  change s.stampedAfter now = .node (s.focus.stamp now .root) l r at shape
  have erased : (s.map Entry.key).after = .node x (l.map Entry.key) (r.map Entry.key) := by
    rw [← Spine.erase_stampedAfter s now, shape]
    simp only [BinaryTree.map, Entry.stamp, focus]
  have inorder_eq : inorder (.node x (l.map Entry.key) (r.map Entry.key)) = inorder (t.map Entry.key) := by
    rw [← erased, Spine.inorder_after, prev]
  have ordered : IsBST (.node x (l.map Entry.key) (r.map Entry.key)) := by
    rw [IsBST, inorder_eq]; exact h.ordered
  have mem_eq (y : Fin n) : y ∈ BinaryTree.node x (l.map Entry.key) (r.map Entry.key) ↔ y ∈ t.map Entry.key := by
    change y ∈ inorder _ ↔ y ∈ inorder _
    rw [inorder_eq]
  have closed : ClosedInterval (.node x (l.map Entry.key) (r.map Entry.key)) := by
    intro a ha b hb z hz
    exact (mem_eq _).mpr (h.closed _ ((mem_eq _).mp ha) _ ((mem_eq _).mp hb) _ hz)
  obtain ⟨leftKeys, rightKeys⟩ := split_child_keys ordered (fun y => (mem_eq y).trans (h.keys y))
  have nd : ((inorder s.before).map Entry.key).Nodup := by
    rw [old, ← Deque.Splay.inorder_map]
    exact h.ordered.imp (@ne_of_lt _ _)
  have pn := s.nodup_path Entry.key nd
  have card : (markedSearchRow s).marks.card = s.path.length :=
    (List.toFinset_card_of_nodup pn).trans (List.length_map _)
  have balance := search_step_balance s now (old ▸ h.valid) pn
  rw [shape, potential, old] at balance
  obtain ⟨valid, older⟩ := s.valid_stampedAfter now (old ▸ h.valid) (old ▸ h.older)
  have dates : ∀ e ∈ s.stampedAfter now, (e.date : ℤ) =
      colHeightBelow (addRow H (markedSearchRow s).marks now) e.key (now+1 : ℕ) := by
    intro e hm
    obtain ⟨z, hz, zk, eq⟩ := s.survivor_date now nd hm
    rw [eq, colHeightBelow_add_visit hb]
    change ((if e.key ∈ s.path.map Entry.key then now else z.date : ℕ) : ℤ) =
      if e.key ∈ (s.path.map Entry.key).toFinset then _ else _
    simp only [List.mem_toFinset]
    split_ifs
    · rfl
    · rw [← zk]; exact h.dates z (old ▸ hz)
  rw [shape] at valid older dates
  refine ⟨markedSearchRow s, l, r, focus, ?_, ?_,
    search_step_facts_of_closed h.ordered h.closed h.valid h.dates hl, by omega, ?_, ?_⟩
  · intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    apply (h.keys _).mp
    apply key_mem
    rw [← old]
    exact s.inorder_perm_path_offPath.mem_iff.mpr (List.mem_append_left _ he)
  · simp only [op, splitWithCost, keys, Spine.rotations_eq_after, erased, card]
    simp [Spine.map, Spine.path]
  · exact ⟨ordered.left, closed.left ordered, leftKeys, valid.1, (older_node_iff.mp older).2.1,
      fun e he => dates e (mem_node_iff.mpr (Or.inl he))⟩
  · exact ⟨ordered.right, closed.right ordered, rightKeys, valid.2.1, (older_node_iff.mp older).2.2,
      fun e he => dates e (mem_node_iff.mpr (Or.inr (Or.inr he)))⟩

end DynamicallySuboptimal.Split.Splay
