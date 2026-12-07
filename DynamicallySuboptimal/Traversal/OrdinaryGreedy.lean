import DynamicallySuboptimal.Traversal.Preorder
import DynamicallySuboptimal.PatternAvoidance.OrdinaryGreedyPatternLinear

/-!
# Ordinary Geometric Greedy on Path and Branching Preorders

Linear geometric touch bounds for ordinary Greedy on BST preorders and path
preorders, starting from any prescribed initial BST.
-/

namespace DynamicallySuboptimal.Traversal

open Snapshot PatternAvoidance

/-- One uniform constant bounds positive-row geometric Greedy touches on the
preorder traversal of any BST `U`, starting from any prescribed initial BST `T`. -/
theorem exists_ordinaryGreedy_traversal_bound :
    ∃ C : ℕ, ∀ {n : ℕ} (T U : BST.BSTree n),
      positiveRowCostFrom T.initialHeights (treePreorder U.tree) ≤ C * n := by
  obtain ⟨C, h⟩ := exists_ordinaryGreedy_linear_cost_of_avoidsPermutation 3
  refine ⟨C, fun T U => ?_⟩
  have hg := (h pattern231).2 _ T (treePreorder U.tree) (preorder_strictPermutation U)
    (preorder_avoidsPermutation231 U)
  simpa only [(preorder_strictPermutation U).2] using hg

/-- Specialization of the traversal bound to path-shaped target trees. -/
theorem exists_ordinaryGreedy_path_bound :
    ∃ C : ℕ, ∀ {n : ℕ} (T U : BST.BSTree n), IsPath U.tree →
      positiveRowCostFrom T.initialHeights (treePreorder U.tree) ≤ C * n := by
  obtain ⟨C, h⟩ := exists_ordinaryGreedy_traversal_bound
  exact ⟨C, fun T U _ => h T U⟩

end DynamicallySuboptimal.Traversal
