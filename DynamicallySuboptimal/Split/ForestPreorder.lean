import DynamicallySuboptimal.Split.Forest
import DynamicallySuboptimal.Traversal.Preorder

/-! Serializing independent split components into the preorder of their pivot tree. -/

namespace DynamicallySuboptimal.Split

open Snapshot

variable {α σ : Type*} [LinearOrder α]

private theorem filter_sides (p : α) (l r : List α)
    (below : ∀ a ∈ l, a < p) (above : ∀ a ∈ r, p < a) :
    (l ++ r).filter (· < p) = l ∧ (l ++ r).filter (p < ·) = r := by
  have ll : l.filter (· < p) = l := List.filter_eq_self.mpr (by simpa using below)
  have rr : r.filter (p < ·) = r := List.filter_eq_self.mpr (by simpa using above)
  have lr : l.filter (p < ·) = [] := List.filter_eq_nil_iff.mpr (by
    intro a ha
    simpa using not_lt_of_gt (below a ha))
  have rl : r.filter (· < p) = [] := List.filter_eq_nil_iff.mpr (by
    intro a ha
    simpa using not_lt_of_gt (above a ha))
  simp [List.filter_append, ll, rr, lr, rl]

/-- Serial preorder and arbitrary chronological order produce identical final
component states and total cost for every component-local split operation. -/
theorem Forest.run_preorder_splitTree (op : σ → α → σ × σ × ℕ) (s : σ) (xs : List α) :
    Forest.run op (.component s) (treePreorder (splitTree xs)) = Forest.run op (.component s) xs := by
  fun_induction splitTree xs generalizing s with
  | case1 => rfl
  | case2 p xs ihl ihr =>
    have hl (a : α) (ha : a ∈ treePreorder (splitTree (xs.filter (· < p)))) : a < p := by
      simpa using (List.mem_filter.mp ((mem_splitTree ..).mp (mem_treePreorder_iff.mp ha))).2
    have hr (a : α) (ha : a ∈ treePreorder (splitTree (xs.filter (p < ·)))) : p < a := by
      simpa using (List.mem_filter.mp ((mem_splitTree ..).mp (mem_treePreorder_iff.mp ha))).2
    obtain ⟨left, right⟩ := filter_sides p _ _ hl hr
    simp only [treePreorder_node, run_component_cons, left, right, ihl, ihr]

/-- Running more operations only adds nonnegative cost. -/
theorem Forest.cost_prefix_le (op : σ → α → σ × σ × ℕ) (f : Forest α σ) (xs ys : List α) :
    (run op f xs).2 ≤ (run op f (xs ++ ys)).2 := by
  induction xs generalizing f with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [List.cons_append, run]
    exact Nat.add_le_add_left (ih _) _

/-- Every partial chronological schedule is bounded by a full preorder on the
same key universe. Appending all keys completes the pivot tree, and revisits
to separators already present contribute zero work. -/
theorem Forest.exists_full_preorder_cost_ge {n : ℕ} (op : σ → Fin n → σ × σ × ℕ)
    (s : σ) (xs : List (Fin n)) :
    ∃ U : BST.BSTree n, (run op (.component s) xs).2 ≤
      (run op (.component s) (treePreorder U.tree)).2 := by
  let ys := xs ++ List.finRange n
  have order : BST.inorder (splitTree ys) = List.finRange n := by
    apply (splitTree_isBST ys).eq_of_mem_iff (List.sortedLT_finRange n).pairwise
    intro a
    exact iff_of_true ((mem_splitTree a ys).mpr (List.mem_append_right _ (List.mem_finRange a)))
      (List.mem_finRange a)
  refine ⟨⟨splitTree ys, order⟩, ?_⟩
  rw [run_preorder_splitTree]
  exact cost_prefix_le op (.component s) xs (List.finRange n)

end DynamicallySuboptimal.Split
