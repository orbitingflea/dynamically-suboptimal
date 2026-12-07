import DynamicallySuboptimal.PatternAvoidance.PermutationMatrixBlocks
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod

namespace DynamicallySuboptimal.Geometry

/-- The largest support of a square matrix of dimension `n` avoiding `p`.
This finite supremum is a definition, not an extremal-bound hypothesis. -/
noncomputable def permutationExtremal {k : ℕ} (p : Equiv.Perm (Fin k)) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).powerset.filter
    (AvoidsPermutation p)).sup Finset.card

theorem card_le_permutationExtremal {k n : ℕ} {p : Equiv.Perm (Fin k)}
    {S : Finset (Fin n × Fin n)} (h : AvoidsPermutation p S) :
    S.card ≤ permutationExtremal p n := by
  classical
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), h⟩

theorem permutationExtremal_le {k n : ℕ} {p : Equiv.Perm (Fin k)} {B : ℕ}
    (h : ∀ S : Finset (Fin n × Fin n), AvoidsPermutation p S → S.card ≤ B) :
    permutationExtremal p n ≤ B := by
  classical
  apply Finset.sup_le
  intro S hS
  exact h S (Finset.mem_filter.mp hS).2

theorem permutationExtremal_zero {k : ℕ} (p : Equiv.Perm (Fin k)) :
    permutationExtremal p 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply permutationExtremal_le
  intro S _
  exact le_trans (Finset.card_le_card (Finset.subset_univ S)) (by simp)

theorem permutationExtremal_one_le {k : ℕ} (p : Equiv.Perm (Fin k)) :
    permutationExtremal p 1 ≤ 1 := by
  apply permutationExtremal_le
  intro S _
  exact le_trans (Finset.card_le_card (Finset.subset_univ S)) (by simp)

theorem permutationExtremal_monotone {k : ℕ} (p : Equiv.Perm (Fin k)) :
    Monotone (permutationExtremal p) := by
  intro n m hnm
  apply permutationExtremal_le
  intro S hS
  let f : Fin n → Fin m := Fin.castLE hnm
  have hf : StrictMono f := by
    intro i j hij
    exact hij
  have hinj : Function.Injective (fun q : Fin n × Fin n => (f q.1, f q.2)) := by
    intro a b hab
    exact Prod.ext (hf.injective (congrArg Prod.fst hab))
      (hf.injective (congrArg Prod.snd hab))
  have himage := avoidsPermutation_image_monotone hf.monotone hf.monotone hS
  have hcard := card_le_permutationExtremal himage
  rwa [Finset.card_image_of_injective S hinj] at hcard

end DynamicallySuboptimal.Geometry
