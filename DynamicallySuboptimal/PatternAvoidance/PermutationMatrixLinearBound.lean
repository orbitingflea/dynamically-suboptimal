import DynamicallySuboptimal.PatternAvoidance.PermutationMatrixExtremal
import DynamicallySuboptimal.PatternAvoidance.PermutationMatrixPartition
import DynamicallySuboptimal.PatternAvoidance.PermutationMatrixRecurrence
import Mathlib.Tactic.Ring

namespace DynamicallySuboptimal.Geometry

/-- A block size strictly greater than the number of points in a block
that uses fewer than `k` rows and fewer than `k` columns. -/
def permutationBlockSize (k : ℕ) : ℕ := (k - 1) ^ 2 + 1

def permutationBlockAdditive (k : ℕ) : ℕ :=
  2 * (permutationBlockSize k) ^ 2 * (k - 1) * Nat.choose (permutationBlockSize k) k

/-- An explicit universal coefficient for avoiding a permutation of size `k`.
The extra one avoids any separate positivity obligation for the binomial term. -/
def permutationLinearConstant (k : ℕ) : ℕ :=
  (permutationBlockAdditive k + 1) * permutationBlockSize k

theorem permutationExtremal_block_recurrence {k : ℕ} (p : Equiv.Perm (Fin k))
    (N : ℕ) :
    permutationExtremal p (permutationBlockSize k * N) ≤
      (k - 1) ^ 2 * permutationExtremal p N + permutationBlockAdditive k * N := by
  rw [Nat.mul_comm (permutationBlockSize k) N]
  apply permutationExtremal_le
  intro S hS
  have h := card_le_block_recurrence_of_avoidsPermutation p S hS
  have hcontract : AvoidsPermutation p (matrixBlockContract S) :=
    avoidsPermutation_matrixBlockContract p S hS
  exact h.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left ((k - 1) ^ 2) (card_le_permutationExtremal hcontract)) _)

/-- Every square matrix avoiding a fixed permutation of size at least two
has a linear number of points. All block-count and recurrence premises are
discharged here; the only hypotheses are the dimension and avoidance. -/
theorem permutationExtremal_le_linear {k : ℕ} (hk : 2 ≤ k)
    (p : Equiv.Perm (Fin k)) (n : ℕ) :
    permutationExtremal p n ≤ permutationLinearConstant k * n := by
  have hsub : 1 ≤ k - 1 := by omega
  have hsq : 1 ≤ (k - 1) ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hsub hsub
  have hs : 1 < permutationBlockSize k := by unfold permutationBlockSize; omega
  have hbase : permutationExtremal p 1 ≤ permutationBlockAdditive k + 1 :=
    (permutationExtremal_one_le p).trans (by omega)
  have hcoef : (k - 1) ^ 2 * (permutationBlockAdditive k + 1) +
      permutationBlockAdditive k ≤
      permutationBlockSize k * (permutationBlockAdditive k + 1) := by
    calc
      _ ≤ (k - 1) ^ 2 * (permutationBlockAdditive k + 1) +
          (permutationBlockAdditive k + 1) := Nat.add_le_add_left (by omega) _
      _ = permutationBlockSize k * (permutationBlockAdditive k + 1) := by
        unfold permutationBlockSize
        ring
  exact block_recurrence_linear_bound hs (permutationExtremal_monotone p)
    (permutationExtremal_zero p) hbase (permutationExtremal_block_recurrence p) hcoef n

theorem card_le_permutationLinearConstant_mul_dimension {k n : ℕ}
    (hk : 2 ≤ k) {p : Equiv.Perm (Fin k)} {S : Finset (Fin n × Fin n)}
    (havoid : AvoidsPermutation p S) :
    S.card ≤ permutationLinearConstant k * n :=
  (card_le_permutationExtremal havoid).trans (permutationExtremal_le_linear hk p n)

end DynamicallySuboptimal.Geometry
