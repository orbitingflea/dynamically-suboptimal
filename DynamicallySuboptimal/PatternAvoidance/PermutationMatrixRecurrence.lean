/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Linear bounds from a matrix block recurrence

For a monotone function `F : ℕ → ℕ` with `F 0 = 0`, the recurrence
`F (s * N) ≤ a * F N + B * N` yields a linear bound whenever `C` satisfies
`F 1 ≤ C` and `a * C + B ≤ s * C`.
-/

namespace DynamicallySuboptimal.Geometry

/-- The block recurrence bounds the values at powers of the block size. -/
theorem block_recurrence_bound_at_powers {F : ℕ → ℕ} {s a B C : ℕ}
    (hbase : F 1 ≤ C)
    (hstep : ∀ N : ℕ, F (s * N) ≤ a * F N + B * N)
    (hcoef : a * C + B ≤ s * C) (d : ℕ) :
    F (s ^ d) ≤ C * s ^ d := by
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    rw [pow_succ']
    calc
      F (s * s ^ d) ≤ a * F (s ^ d) + B * s ^ d := hstep (s ^ d)
      _ ≤ a * (C * s ^ d) + B * s ^ d :=
        Nat.add_le_add_right (Nat.mul_le_mul_left a ih) _
      _ = (a * C + B) * s ^ d := by ring
      _ ≤ (s * C) * s ^ d := Nat.mul_le_mul_right (s ^ d) hcoef
      _ = C * (s * s ^ d) := by ring

/-- A positive integer lies below a power of a base greater than one,
and that power is at most the base times the integer. -/
theorem exists_bounding_power {s n : ℕ} (hs : 1 < s) (hn : 0 < n) :
    ∃ d : ℕ, n ≤ s ^ d ∧ s ^ d ≤ s * n := by
  refine ⟨Nat.log s n + 1, (Nat.lt_pow_succ_log_self hs n).le, ?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left s (Nat.pow_log_le_self s (Nat.ne_of_gt hn))

/-- Monotonicity and rounding to the next block-size power turn a block
recurrence into a global linear bound. This theorem is conditional on the
stated numerical recurrence; it makes no matrix-avoidance claim. -/
theorem block_recurrence_linear_bound {F : ℕ → ℕ} {s a B C : ℕ}
    (hs : 1 < s) (hmono : Monotone F) (hzero : F 0 = 0)
    (hbase : F 1 ≤ C)
    (hstep : ∀ N : ℕ, F (s * N) ≤ a * F N + B * N)
    (hcoef : a * C + B ≤ s * C) (n : ℕ) :
    F n ≤ C * s * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hzero]
  · obtain ⟨d, hnd, hdn⟩ := exists_bounding_power hs hn
    calc
      F n ≤ F (s ^ d) := hmono hnd
      _ ≤ C * s ^ d := block_recurrence_bound_at_powers hbase hstep hcoef d
      _ ≤ C * (s * n) := Nat.mul_le_mul_left C hdn
      _ = C * s * n := by ring

end DynamicallySuboptimal.Geometry
