import DynamicallySuboptimal.PatternAvoidance.PatternLinearSnapshot
import DynamicallySuboptimal.PatternAvoidance.SnapshotUnitFamilies

/-! Charging tied visits in an endpoint search to earlier visits on the same column. -/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

open DynamicallySuboptimal.Geometry

/-- If at most half the marks tie with a previous date on the request ray,
strict records still give a uniform linear bound on each fixed avoidance class. -/
theorem exists_card_snapshot_le_mul_length_of_half_tied {s : ℕ} (π : Equiv.Perm (Fin s)) :
    ∃ C : ℕ, ∀ (n : ℕ) (X : List (Fin n)) (S : RepresentativeSnapshot X),
      IsStrictPermutation X → AvoidsPermutation π (initialGrid X) →
      2 * S.tiedMarks.card ≤ S.grid.card → S.grid.card ≤ C * X.length := by
  obtain ⟨C, hC⟩ := exists_card_snapshot_le_mul_length_of_mul_profile_budget π 6 (by decide)
  refine ⟨C, fun n X S hperm hav ht => hC n X S hperm hav ?_⟩
  have hc := S.card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks
  have hlen := hperm.2
  have hm : S.grid.card ≤ 4 * X.length + 2 * S.representatives.card := by omega
  have hm' : (S.grid.card : ℝ) ≤ 4 * X.length + 2 * S.representatives.card := by
    exact_mod_cast hm
  have hrep := S.card_representatives_le_length_add_twoDirectionProfile_one
  have hf := S.twoDirectionProfile_nonneg 1
  push_cast
  linarith

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
