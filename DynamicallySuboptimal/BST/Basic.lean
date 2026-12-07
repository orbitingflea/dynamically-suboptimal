import Mathlib.Order.WithBot

namespace DynamicallySuboptimal

/-- `z` lies between `a` and `x`, including both endpoints. -/
def keyBetween {n : ℕ} (a x z : Fin n) : Prop :=
  min a x ≤ z ∧ z ≤ max a x

instance instDecidableKeyBetween {n : ℕ} (a x z : Fin n) :
    Decidable (keyBetween a x z) := by
  unfold keyBetween
  infer_instance

/-- A column with no point has height `⊥`; actual points have integer heights.
Integer heights leave room for the negative rows used to encode an initial BST. -/
abbrev Height := WithBot ℤ

/-- The highest point currently present in each key-column. -/
abbrev HeightState (n : ℕ) := Fin n → Height

/-- No column has been touched yet. -/
def emptyHeights (n : ℕ) : HeightState n := fun _ => ⊥

/-- The height of access row `t`. -/
def rowHeight (t : ℕ) : Height := ((t : ℤ) : Height)

/-- Every point represented by `h` lies strictly below the next row `t`. -/
def FreshAt {n : ℕ} (h : HeightState n) (t : ℕ) : Prop :=
  ∀ x, h x < rowHeight t

end DynamicallySuboptimal
