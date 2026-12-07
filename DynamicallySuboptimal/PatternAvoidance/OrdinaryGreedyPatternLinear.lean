import DynamicallySuboptimal.PatternAvoidance.PatternLinearSnapshot
import DynamicallySuboptimal.PatternAvoidance.GreedyRepresentativeSnapshot
import DynamicallySuboptimal.PatternAvoidance.SnapshotUnitFamilies
import DynamicallySuboptimal.BST.InitialTree

/-!
# Ordinary Geometric Greedy on Pattern-Avoiding Permutations

The positive rows of an ordinary geometric Greedy execution form a representative
snapshot in which every nonoriginal touch with a positive predecessor is a strict
record. This yields a uniform linear bound for every fixed forbidden permutation
from either the empty grid or any prescribed initial BST.
-/

namespace DynamicallySuboptimal.PatternAvoidance

open DynamicallySuboptimal.Geometry Snapshot BST

/-- The width-one profile accounts for all charged points except the
input points, first positive contacts, and contacts sourced at originals. -/
theorem greedySnapshot_card_le_three_mul_length_add_twoDirectionProfile_one {n : ℕ}
    (initial : History n) (heights : HeightState n) (rep : Represents initial heights)
    (below : HistoryBelow initial 1) (X : List (Fin n)) (hlen : X.length = n) :
    let S := greedyRepresentativeSnapshotFrom initial heights rep below X
    (S.grid.card : ℝ) ≤ 3 * X.length + S.twoDirectionProfile 1 := by
  let S := greedyRepresentativeSnapshotFrom initial heights rep below X
  have hgrid := S.card_grid_le_twice_length_add_representatives hlen (by
    intro p hp hp0 hpos
    exact RepresentativeSnapshot.mem_representatives.mp
      (mem_greedyRepresentativeSnapshotFrom_representatives_iff.mpr ⟨hp, hp0, hpos⟩))
  have hgridR : (S.grid.card : ℝ) ≤ 2 * X.length + S.representatives.card := by
    exact_mod_cast hgrid
  exact show (S.grid.card : ℝ) ≤ _ by
    linarith only [hgridR, S.card_representatives_le_length_add_twoDirectionProfile_one]

/-- For any pattern length `s`, one linear coefficient works uniformly over all
forbidden permutations `π` of length `s` and every initial history represented
below the first access row. Only the positive rows contribute to the cost. -/
theorem exists_positiveRowCostFrom_le_mul_length_of_avoidsPermutation (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (initial : History n) (heights : HeightState n),
      Represents initial heights → HistoryBelow initial 1 → ∀ (X : List (Fin n)),
      IsStrictPermutation X → AvoidsPermutation π (initialGrid X) →
        positiveRowCostFrom heights X ≤ C * X.length := by
  obtain ⟨C, hC⟩ :=
    RepresentativeSnapshot.exists_card_snapshot_le_mul_length_of_mul_profile_budget_of_length_eq
      s 3 (by decide)
  refine ⟨C, fun π n initial heights rep below X hperm havoid => ?_⟩
  let S := greedyRepresentativeSnapshotFrom initial heights rep below X
  have hunit := greedySnapshot_card_le_three_mul_length_add_twoDirectionProfile_one
    initial heights rep below X hperm.2
  have h := hC π n X S hperm.2 havoid (by
    have hf := S.twoDirectionProfile_nonneg 1
    push_cast
    linarith only [hunit, hf])
  simpa only [S, card_grid_greedyRepresentativeSnapshotFrom] using h

/-- Uniform linear bound for both empty-grid and prescribed-tree ordinary geometric Greedy
on permutations avoiding any pattern `π` of length `s`, with constant depending only on `s`. -/
theorem exists_ordinaryGreedy_linear_cost_of_avoidsPermutation (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)),
      (∀ (n : ℕ) (X : List (Fin n)), IsStrictPermutation X →
        AvoidsPermutation π (initialGrid X) → positiveRowCost X ≤ C * X.length) ∧
      (∀ (n : ℕ) (tree : BST.BSTree n) (X : List (Fin n)),
        IsStrictPermutation X → AvoidsPermutation π (initialGrid X) →
          positiveRowCostFrom tree.initialHeights X ≤ C * X.length) := by
  obtain ⟨C, hC⟩ := exists_positiveRowCostFrom_le_mul_length_of_avoidsPermutation s
  refine ⟨C, fun π => ⟨?_, ?_⟩⟩
  · intro n X hperm havoid
    exact hC π n ∅ (emptyHeights n) (represents_emptyHeights n) (historyBelow_empty n 1)
      X hperm havoid
  · intro n tree X hperm havoid
    exact hC π n tree.initialStack tree.initialHeights tree.represents_initialStack
      tree.initialStack_historyBelow_one X hperm havoid

end DynamicallySuboptimal.PatternAvoidance
