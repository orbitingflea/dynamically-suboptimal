import DynamicallySuboptimal.Splay.SplayRun
import DynamicallySuboptimal.Traversal.Preorder

/-! Search-path cost of ordinary bottom-up splaying on fixed-pattern classes and BST preorders. -/

namespace DynamicallySuboptimal.Traversal.Splay

open Snapshot DynamicallySuboptimal.Geometry

theorem exists_cost_bound_of_avoidsPermutation (k : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin k)) {n : ℕ} (T : BST.BSTree n) (X : List (Fin n)),
      IsStrictPermutation X → AvoidsPermutation π (initialGrid X) → cost T X ≤ C * X.length := by
  obtain ⟨C, h⟩ := exists_search_cost_bound k
  refine ⟨C, fun π {n} T X perm avoid => ?_⟩
  obtain ⟨rows, reqs, eq, cert⟩ := exists_certified_search_rows T X
  have bound := h π rows cert (reqs ▸ perm) (reqs ▸ avoid)
  have hlen := congrArg List.length reqs
  simpa only [eq, List.length_map] using bound.trans_eq (congrArg (C * ·) (by simpa using hlen))

theorem exists_traversal_bound :
    ∃ C : ℕ, ∀ {n : ℕ} (T U : BST.BSTree n), cost T (treePreorder U.tree) ≤ C * n := by
  obtain ⟨C, h⟩ := exists_cost_bound_of_avoidsPermutation 3
  refine ⟨C, fun T U => ?_⟩
  simpa only [(preorder_strictPermutation U).2] using
    h pattern231 T _ (preorder_strictPermutation U) (preorder_avoidsPermutation231 U)

theorem exists_path_bound :
    ∃ C : ℕ, ∀ {n : ℕ} (T U : BST.BSTree n), IsPath U.tree →
      cost T (treePreorder U.tree) ≤ C * n := by
  obtain ⟨C, h⟩ := exists_traversal_bound
  exact ⟨C, fun T U _ => h T U⟩

end DynamicallySuboptimal.Traversal.Splay
