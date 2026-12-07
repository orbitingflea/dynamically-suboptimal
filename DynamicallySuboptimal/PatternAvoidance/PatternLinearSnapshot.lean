import DynamicallySuboptimal.PatternAvoidance.PatternLinearReduction
import DynamicallySuboptimal.PatternAvoidance.SnapshotGridStep
import DynamicallySuboptimal.PatternAvoidance.SnapshotPointCounting
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Linear point counts from a unit-width representative budget

The grid contraction is shared by the alternating and ordinary Greedy
proofs. A snapshot of the access rows is enough for the multiscale
argument once its unit-width profile accounts for the fine points.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

open DynamicallySuboptimal.Geometry Multiscale

/-- A pattern-avoiding snapshot with initial accounting `N ≤ B*(m + F(1))`
has a linear point bound. The numerical constant depends only on `(s, B)`
and is independent of the pattern `π`, the snapshot, and the access list.
The key count equals the row count, and the requests may repeat. -/
theorem exists_card_snapshot_le_mul_length_of_mul_profile_budget_of_length_eq
    (s B : ℕ) (hB : 0 < B) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (X : List (Fin n))
      (S : RepresentativeSnapshot X),
      X.length = n → AvoidsPermutation π (initialGrid X) →
      (S.grid.card : ℝ) ≤ (B : ℝ) * (X.length + S.twoDirectionProfile 1) →
      S.grid.card ≤ C * X.length := by
  by_cases hs : 2 ≤ s
  · let K := gridStepConstant s
    let a := s * 7 - 1
    obtain ⟨A, hA⟩ := exists_linear_constant_of_grid_step (2 * K) a B hB
    obtain ⟨C, hC⟩ := exists_nat_ge A
    refine ⟨C, fun π n X S hlen havoid hunit => ?_⟩
    have hquad := S.card_grid_le_length_square hlen
    by_cases hn : n = 0
    · have hzero := hlen.trans hn
      simpa only [hzero, mul_zero, zero_pow (by decide : 2 ≠ 0)] using hquad
    let : NeZero n := ⟨hn⟩
    have hcoeff : ((2 * K : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 2 * K)).le
    have hbound := hA X.length (S.grid.card : ℝ) (S.twoDirectionProfile 1)
      S.twoDirectionProfile (Nat.cast_nonneg _) (by exact_mod_cast hquad) hunit
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
      S.twoDirectionProfile_nonneg (fun _ hD => S.twoDirectionProfile_eq_zero_of_length_le hD)
      (by
        intro D d k hD hd hfactor hk
        have hreflect :
            AvoidsPermutation (π.trans Fin.revPerm) (initialGrid (X.map Fin.rev)) := by
          rw [initialGrid_reflect]
          exact (avoidsPermutation_reflectHistory_iff _ _).mpr havoid
        have hstep := S.twoDirectionProfile_le_step_of_snapshot
          (fun _ _ _ _ hd' hdBound hk' _ hE =>
            exists_rightward_grid_step hlen π hs havoid hd' hk' hdBound hE)
          (fun _ _ _ _ hd' hdBound hk' _ hE =>
            exists_rightward_grid_step (by simpa only [List.length_map] using hlen)
              (π.trans Fin.revPerm) hs hreflect hd' hk' hdBound hE)
          hD hd hfactor hk
        have hnext := S.twoDirectionProfile_nonneg (D * d)
        exact hstep.trans (mul_le_mul_of_nonneg_right hcoeff (by unfold logFactor; positivity)))
    exact_mod_cast hbound.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))
  · refine ⟨0, fun π _ X S hlen havoid _ => ?_⟩
    have hquad := S.card_grid_le_length_square hlen
    have hzero := length_eq_zero_of_avoidsPermutation_of_size_le_one π (by omega) havoid
    simpa only [hzero, zero_mul, zero_pow (by decide : 2 ≠ 0)] using hquad

/-- A fixed-pattern snapshot with initial accounting `N ≤ B*(m + F(1))`
has a linear point bound. The numerical constant is independent of the
snapshot and the access list. -/
theorem exists_card_snapshot_le_mul_length_of_mul_profile_budget {s : ℕ}
    (π : Equiv.Perm (Fin s)) (B : ℕ) (hB : 0 < B) :
    ∃ C : ℕ, ∀ (n : ℕ) (X : List (Fin n)) (S : RepresentativeSnapshot X),
      IsStrictPermutation X → AvoidsPermutation π (initialGrid X) →
      (S.grid.card : ℝ) ≤ (B : ℝ) * (X.length + S.twoDirectionProfile 1) →
      S.grid.card ≤ C * X.length := by
  obtain ⟨C, hC⟩ := exists_card_snapshot_le_mul_length_of_mul_profile_budget_of_length_eq s B hB
  exact ⟨C, fun n X S hperm => hC π n X S hperm.2⟩

/-- A fixed-pattern snapshot with initial accounting `N ≤ B*m + F(1)`
has a linear point bound. The numerical constant is independent of the
snapshot and the access list. -/
theorem exists_card_snapshot_le_mul_length_of_avoidsPermutation {s : ℕ}
    (π : Equiv.Perm (Fin s)) (B : ℕ) (hB : 0 < B) :
    ∃ C : ℕ, ∀ (n : ℕ) (X : List (Fin n)) (S : RepresentativeSnapshot X),
      IsStrictPermutation X → AvoidsPermutation π (initialGrid X) →
      (S.grid.card : ℝ) ≤ (B : ℝ) * X.length + S.twoDirectionProfile 1 →
      S.grid.card ≤ C * X.length := by
  obtain ⟨C, hC⟩ := exists_card_snapshot_le_mul_length_of_mul_profile_budget π B hB
  refine ⟨C, fun n X S hperm havoid hunit => hC n X S hperm havoid ?_⟩
  have hB' : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  nlinarith only [hunit, mul_nonneg (sub_nonneg.mpr hB') (S.twoDirectionProfile_nonneg 1)]

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
