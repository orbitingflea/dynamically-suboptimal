import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Monotone.Basic

namespace DynamicallySuboptimal.Geometry

/-- A permutation occurs in a finite point set when strictly ordered row and
column selections contain its prescribed points. Coordinates are `(column,row)`.
Repeated row or column coordinates are not permitted within an occurrence. -/
def ContainsPermutation {α β : Type*} [Preorder α] [Preorder β]
    {k : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (α × β)) : Prop :=
  ∃ (r : Fin k → β) (c : Fin k → α),
    StrictMono r ∧ StrictMono c ∧ ∀ i, (c (p i), r i) ∈ S

/-- Strict permutation avoidance for a finite point set. -/
def AvoidsPermutation {α β : Type*} [Preorder α] [Preorder β]
    {k : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (α × β)) : Prop :=
  ¬ ContainsPermutation p S

theorem containsPermutation_image {α β γ δ : Type*}
    [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]
    [DecidableEq γ] [DecidableEq δ]
    {k : ℕ} {p : Equiv.Perm (Fin k)} {S : Finset (α × β)}
    {f : α → γ} {g : β → δ} (hf : StrictMono f) (hg : StrictMono g)
    (h : ContainsPermutation p S) :
    ContainsPermutation p (S.image fun q => (f q.1, g q.2)) := by
  classical
  obtain ⟨r, c, hr, hc, hmem⟩ := h
  refine ⟨g ∘ r, f ∘ c, hg.comp hr, hf.comp hc, ?_⟩
  intro i
  exact Finset.mem_image.mpr ⟨(c (p i), r i), hmem i, rfl⟩

end DynamicallySuboptimal.Geometry
