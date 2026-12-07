import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Inflating an outer permutation with column-pattern blocks

Each point of an outer permutation is replaced by a fixed binary pattern with
one required entry per column.
-/

namespace DynamicallySuboptimal.Geometry

/-- Replace the point in outer column `j` by `Q` in row block `π.symm j`.
Column blocks have width `a`, and row blocks have height `h`. -/
def columnPatternInflation {k h a : ℕ} (π : Equiv.Perm (Fin k))
    (Q : Fin a → Fin h) : Fin (k * a) → Fin (k * h) :=
  fun x => finProdFinEquiv
    (π.symm (finProdFinEquiv.symm x).1, Q (finProdFinEquiv.symm x).2)

@[simp] theorem columnPatternInflation_apply_pair {k h a : ℕ}
    (π : Equiv.Perm (Fin k)) (Q : Fin a → Fin h) (i : Fin k) (b : Fin a) :
    columnPatternInflation π Q (finProdFinEquiv (π i, b)) =
      finProdFinEquiv (i, Q b) := by
  simp [columnPatternInflation]

theorem columnPatternBlock_strictMono {k a : ℕ} (i : Fin k) :
    StrictMono (fun b : Fin a => finProdFinEquiv (i, b)) := by
  intro b c hbc
  change b.val + a * i.val < c.val + a * i.val
  exact Nat.add_lt_add_right hbc _

/-- Every index of an earlier block precedes every index of a later
block, independently of their local offsets. -/
theorem columnPatternBlock_separated {k a : ℕ} {i j : Fin k}
    (hij : i < j) (b c : Fin a) :
    finProdFinEquiv (i, b) < finProdFinEquiv (j, c) := by
  change b.val + a * i.val < c.val + a * j.val
  have hbij : i.val + 1 ≤ j.val := hij
  have hscaled := Nat.mul_le_mul_left a hbij
  have hb := b.isLt
  nlinarith

/-- Seven-column, two-row marker configuration ordered left to right. -/
def sevenColumnPattern : Fin 7 → Fin 2 := ![0, 0, 1, 1, 1, 0, 0]

end DynamicallySuboptimal.Geometry
