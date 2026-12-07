import DynamicallySuboptimal.Split.ForestPreorder
import DynamicallySuboptimal.Split.SplayRun

/-! Lucas's split bound for bottom-up splaying from a prescribed initial BST. -/

namespace DynamicallySuboptimal.Split.Splay

open Snapshot BST Deque Traversal

/-- From every initial tree, the total number of path vertices visited by
bottom-up Splay during any legal sequence of splits is linear in its key count.
Here a legal sequence lists distinct pivots, and can stop with a nonempty forest. -/
theorem exists_split_bound :
    ∃ C : ℕ, ∀ {n : ℕ} (T : BSTree n) (xs : List (Fin n)), xs.Nodup →
      cost T xs ≤ C * n := by
  obtain ⟨C, count⟩ := Traversal.Splay.exists_search_cost_bound 3
  refine ⟨C, fun {n} T xs _ => ?_⟩
  obtain ⟨U, le⟩ := Forest.exists_full_preorder_cost_ge op T.tree xs
  have perm := preorder_strictPermutation U
  obtain ⟨rows, req, sum, cert⟩ := exists_certified_rows T _ perm.1
  have bound := count pattern231 rows cert (req ▸ perm) (req ▸ preorder_avoidsPermutation231 U)
  have len : rows.length = n := (List.length_map ..).symm.trans ((congrArg List.length req).trans perm.2)
  rw [sum, len] at bound
  exact le.trans bound

end DynamicallySuboptimal.Split.Splay
