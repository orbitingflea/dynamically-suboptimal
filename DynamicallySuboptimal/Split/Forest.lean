import DynamicallySuboptimal.BST.Tree

/-! Chronological split operations act on one component of an ordered forest.
A separator stores the pivot already removed from that component. -/

namespace DynamicallySuboptimal.Split

/-- A leaf is a live component. An internal pivot routes subsequent operations
into the two components that its deletion created. -/
inductive Forest (α σ : Type*) where
  | component (state : σ)
  | cut (pivot : α) (left right : Forest α σ)

namespace Forest

variable {α σ : Type*} [LinearOrder α]

/-- Split the selected component and charge its local cost. A repeated pivot
has already been removed and produces no change. -/
def step (op : σ → α → σ × σ × ℕ) : Forest α σ → α → Forest α σ × ℕ
  | .component s, x =>
      let (l, r, c) := op s x
      (.cut x (.component l) (.component r), c)
  | .cut p l r, x =>
      if x < p then
        let (l', c) := step op l x
        (.cut p l' r, c)
      else if p < x then
        let (r', c) := step op r x
        (.cut p l r', c)
      else (.cut p l r, 0)

/-- Final forest and sum of operation costs in chronological order. -/
def run (op : σ → α → σ × σ × ℕ) (f : Forest α σ) : List α → Forest α σ × ℕ
  | [] => (f, 0)
  | x :: xs =>
      let (f', c) := step op f x
      let (f'', d) := run op f' xs
      (f'', c + d)

/-- After a split, projecting the remaining chronological sequence onto each
side gives exactly the final states and costs in those two components. -/
theorem run_cut (op : σ → α → σ × σ × ℕ) (p : α) (l r : Forest α σ) (xs : List α) :
    run op (.cut p l r) xs =
      (.cut p (run op l (xs.filter (· < p))).1 (run op r (xs.filter (p < ·))).1,
        (run op l (xs.filter (· < p))).2 + (run op r (xs.filter (p < ·))).2) := by
  induction xs generalizing l r with
  | nil => simp [run]
  | cons x xs ih =>
    rcases lt_trichotomy x p with h | rfl | h
    · simp [run, step, h, not_lt_of_gt h, ih, Nat.add_assoc]
    · simp [run, step, ih]
    · simp [run, step, h, not_lt_of_gt h, ih, Nat.add_left_comm]

/-- Recurrence for the first operation on a component and its two projected runs. -/
theorem run_component_cons (op : σ → α → σ × σ × ℕ) (s : σ) (x : α) (xs : List α) :
    run op (.component s) (x :: xs) =
      (.cut x (run op (.component (op s x).1) (xs.filter (· < x))).1
          (run op (.component (op s x).2.1) (xs.filter (x < ·))).1,
        (op s x).2.2 + ((run op (.component (op s x).1) (xs.filter (· < x))).2 +
          (run op (.component (op s x).2.1) (xs.filter (x < ·))).2)) := by
  simp only [run, step, run_cut]

end Forest

variable {α : Type*} [LinearOrder α]

set_option wf.preprocess false in
/-- The first pivot is the root, and the pivots on either side recursively
form the left and right subtrees in their original relative order. -/
def splitTree : List α → BinaryTree α
  | [] => .nil
  | x :: xs => .node x (splitTree (xs.filter (· < x))) (splitTree (xs.filter (x < ·)))
termination_by xs => xs.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem mem_splitTree (a : α) (xs : List α) : a ∈ splitTree xs ↔ a ∈ xs := by
  fun_induction splitTree xs with
  | case1 => simp
  | case2 p xs ihl ihr =>
    simp only [BST.mem_node_iff, ihl, ihr, List.mem_filter, decide_eq_true_eq, List.mem_cons]
    grind

theorem splitTree_isBST (xs : List α) : BST.IsBST (splitTree xs) := by
  fun_induction splitTree xs with
  | case1 => simp [BST.IsBST]
  | case2 p xs ihl ihr =>
    rw [BST.IsBST, BST.inorder_node, List.pairwise_append, List.pairwise_cons]
    have below (a : α) (ha : a ∈ splitTree (xs.filter (· < p))) : a < p := by
      simpa using (List.mem_filter.mp ((mem_splitTree ..).mp ha)).2
    have above (a : α) (ha : a ∈ splitTree (xs.filter (p < ·))) : p < a := by
      simpa using (List.mem_filter.mp ((mem_splitTree ..).mp ha)).2
    refine ⟨ihl, ⟨above, ihr⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact below a ha
    · exact lt_trans (below a ha) (above b hb)

end DynamicallySuboptimal.Split
