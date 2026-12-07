import DynamicallySuboptimal.Geometry.Greedy
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Data.Finset.Card

namespace DynamicallySuboptimal

/-- Exact cost of a touched-set trace: one unit for every point placed on an
access row. -/
def traceCost {n : ℕ} (trace : List (Finset (Fin n))) : ℕ :=
  (trace.map Finset.card).sum

@[simp]
theorem traceCost_nil {n : ℕ} :
    traceCost ([] : List (Finset (Fin n))) = 0 := by
  rfl

@[simp]
theorem traceCost_cons {n : ℕ} (touched : Finset (Fin n))
    (trace : List (Finset (Fin n))) :
    traceCost (touched :: trace) = touched.card + traceCost trace := by
  simp [traceCost]

/-- Greedy's positive-row cost from an initial height frontier below row one. -/
def positiveRowCostFrom {n : ℕ} (initial : HeightState n)
    (accesses : List (Fin n)) : ℕ :=
  traceCost (runFrom initial 1 accesses).trace

/-- Greedy's positive-row cost with no explicit initial history. -/
def positiveRowCost {n : ℕ} (accesses : List (Fin n)) : ℕ :=
  positiveRowCostFrom (emptyHeights n) accesses

end DynamicallySuboptimal
