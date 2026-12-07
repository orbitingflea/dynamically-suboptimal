import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted contraction accounting

Numerical telescoping and absorption inequalities for the multiscale grid contraction.
-/

namespace DynamicallySuboptimal.Snapshot

/-- Large bundles can be charged to their unordered pairs. This
division-free form is convenient when summing integer counts. -/
theorem mul_bundle_size_le_four_mul_pairs {k q : ℕ} (hk : 2 ≤ k) (hkq : k ≤ q) :
    k * q ≤ 4 * q.choose 2 := by
  have hq1 : 1 ≤ q := by omega
  have hchoose := Nat.add_one_mul_choose_eq (q - 1) 1
  simp only [Nat.choose_one_right, Nat.sub_add_cancel hq1] at hchoose
  have hfactor : k ≤ 2 * (q - 1) := by omega
  have hmul := Nat.mul_le_mul_left q hfactor
  nlinarith

/-- Small bundles cost `k` per retained representative; large bundles
cost their pair count divided by `k`. Both cases are combined here
without natural-number rounding. -/
theorem mul_bundle_size_le_square_add_four_mul_pairs (k q : ℕ) (hk : 2 ≤ k) :
    k * q ≤ k * k + 4 * q.choose 2 := by
  by_cases hq : q < k
  · exact (Nat.mul_le_mul_left k (le_of_lt hq)).trans (Nat.le_add_right _ _)
  · exact (mul_bundle_size_le_four_mul_pairs hk (by omega : k ≤ q)).trans
      (Nat.le_add_left _ _)

/-- The interval-bundle counting inequality in the grid-step argument.
The geometric bound on the sum of pair counts remains a separate premise. -/
theorem mul_sum_bundle_sizes_le {I : Type*} (S : Finset I) (size : I → ℕ)
    (k : ℕ) (hk : 2 ≤ k) :
    k * (∑ i ∈ S, size i) ≤ k * k * S.card + 4 * ∑ i ∈ S, (size i).choose 2 := by
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ S) =>
    mul_bundle_size_le_square_add_four_mul_pairs k (size i) hk)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ S, (k * k + 4 * (size i).choose 2) := hsum
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, ← Finset.mul_sum]
      ring

/-- Unroll finitely many contraction inequalities with their actual
multiplicative losses. Nonnegative weights are needed when multiplying
the inequalities. -/
theorem weighted_contraction_sum_bound (E W loss error : ℕ → ℝ) (L : ℕ)
    (hW : ∀ i, 0 ≤ W i)
    (hstep : ∀ i < L, E i ≤ loss i * E (i + 1) + error i)
    (hweight : ∀ i < L, W (i + 1) = W i * loss i) :
    W 0 * E 0 ≤ W L * E L + ∑ i ∈ Finset.range L, W i * error i := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hprefix := ih (fun i hi => hstep i (by omega))
      (fun i hi => hweight i (by omega))
    have hlast := mul_le_mul_of_nonneg_left (hstep L (by omega)) (hW L)
    rw [mul_add, ← mul_assoc, ← hweight L (by omega)] at hlast
    rw [Finset.sum_range_succ]
    linarith

/-- Final absorption step deriving a linear bound from the two counting hypotheses. -/
theorem linear_cost_of_group_bounds {N m G C₀ A : ℝ}
    (hC : 0 < C₀) (hcount : N ≤ C₀ * (m + G))
    (hgroups : G ≤ A * m + N / (4 * C₀)) :
    N ≤ (4 * C₀ * (A + 1) / 3) * m := by
  have hmult := mul_le_mul_of_nonneg_left hgroups (by positivity : 0 ≤ 4 * C₀)
  have hcancel : 4 * C₀ * (N / (4 * C₀)) = N :=
    mul_div_cancel₀ N (ne_of_gt (by positivity : 0 < 4 * C₀))
  rw [mul_add, hcancel] at hmult
  nlinarith

end DynamicallySuboptimal.Snapshot
