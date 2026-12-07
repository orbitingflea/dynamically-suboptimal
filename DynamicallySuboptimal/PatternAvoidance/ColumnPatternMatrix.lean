import Mathlib.Data.Finset.Basic
import Mathlib.Order.Fin.Basic

namespace DynamicallySuboptimal.Geometry

/-- Point-set containment of a pattern with one required point per
column. The selected row function has the full pattern-row domain,
including rows with no required point. -/
def ContainsColumnPatternInSet {α β : Type*} [Preorder α] [Preorder β]
    {h a : ℕ} (p : Fin a → Fin h) (S : Finset (α × β)) : Prop :=
  ∃ (rows : Fin h → β) (cols : Fin a → α),
    StrictMono rows ∧ StrictMono cols ∧ ∀ i, (cols i, rows (p i)) ∈ S

def AvoidsColumnPatternInSet {α β : Type*} [Preorder α] [Preorder β]
    {h a : ℕ} (p : Fin a → Fin h) (S : Finset (α × β)) : Prop :=
  ¬ ContainsColumnPatternInSet p S

end DynamicallySuboptimal.Geometry
