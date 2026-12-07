import DynamicallySuboptimal.Split.GreedyForest
import DynamicallySuboptimal.Traversal.Preorder
import DynamicallySuboptimal.BST.InitialTree

/-! Ordinary geometric Greedy touches only linearly many keys over an arbitrary
sequence of splits, including from a prescribed initial tree. -/

namespace DynamicallySuboptimal.Split.Greedy

open Snapshot BST Deque Traversal

/-- One constant works for every initial height profile strictly below row one
and every legal chronological list of pivots, including partial lists. -/
theorem exists_split_bound_from_heights :
    ∃ C : ℕ, ∀ {n : ℕ} (h : HeightState n), FreshAt h 1 → ∀ xs : List (Fin n),
      xs.Nodup → cost h xs ≤ C * n := by
  obtain ⟨C, count⟩ := MarkedRow.exists_linear_cost pattern231
  refine ⟨C, fun {n} h hf xs _ => ?_⟩
  obtain ⟨U, le⟩ := exists_full_preorder_cost_ge h hf xs
  let rs := rows h ∅ 1 (treePreorder U.tree)
  have req : rs.map MarkedRow.request = treePreorder U.tree := requests_rows ..
  have perm := preorder_strictPermutation U
  have bound := count rs (rows_certified h hf _) (req ▸ perm) (req ▸ preorder_avoidsPermutation231 U)
  have len : rs.length = n := (List.length_map ..).symm.trans ((congrArg List.length req).trans perm.2)
  rw [len] at bound
  exact le.trans bound

/-- The ordinary geometric Greedy split conjecture from any prescribed BST. -/
theorem exists_split_bound :
    ∃ C : ℕ, ∀ {n : ℕ} (T : BSTree n) (xs : List (Fin n)), xs.Nodup →
      cost T.initialHeights xs ≤ C * n := by
  obtain ⟨C, bound⟩ := exists_split_bound_from_heights
  exact ⟨C, fun T xs nd => bound T.initialHeights T.initialHeights_freshAt_one xs nd⟩

end DynamicallySuboptimal.Split.Greedy
