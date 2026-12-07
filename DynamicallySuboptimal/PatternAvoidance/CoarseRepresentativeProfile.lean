import DynamicallySuboptimal.PatternAvoidance.UniformGridBands
import DynamicallySuboptimal.PatternAvoidance.RepresentativeConflicts
import DynamicallySuboptimal.Geometry.Grid
import DynamicallySuboptimal.PatternAvoidance.MultiscaleSchedule
import DynamicallySuboptimal.PatternAvoidance.PermutationMatrixLinearBound
import DynamicallySuboptimal.PatternAvoidance.PermutationPatternCompression

/-!
# Side, Ray-Disjointness, and Uniform Occupancy Helpers for Coarse Families
-/

namespace DynamicallySuboptimal.Snapshot

/-- `true` is the left-of-request side, `false` is the right-of-request side. -/
def representativeSide {n : ℕ} (X : List (Fin n)) (p : Point n) : Bool :=
  decide (p.1 < accessColAt X p)

def RepresentativeRaysDisjoint {n : ℕ} (X : List (Fin n)) (leftward : Bool)
    (p q : Point n) : Prop :=
  if leftward then accessColAt X p ≤ q.1 ∨ accessColAt X q ≤ p.1
  else RightRaysDisjoint X p q

theorem uniformTimeBand_one_inj {s t : ℤ} (hs : 0 < s) (ht : 0 < t)
    (h : uniformTimeBand 1 s = uniformTimeBand 1 t) : s = t := by
  simp only [uniformTimeBand, Nat.div_one] at h
  omega

theorem uniformOccupied_avoids {n k : ℕ} {X : List (Fin n)} {π : Equiv.Perm (Fin k)}
    (D : ℕ) (havoid : Geometry.AvoidsPermutation π (initialGrid X)) :
    Geometry.AvoidsPermutation π (uniformOccupied X D) :=
  Geometry.avoidsPermutation_image_monotone
    (uniformKeyBand_monotone D) (uniformTimeBand_monotone D) havoid

theorem uniformOccupied_coordinates_lt_bandCount {n : ℕ} {X : List (Fin n)}
    (hlen : X.length = n) {D : ℕ} (hD : 0 < D) {q : ℕ × ℕ}
    (hq : q ∈ uniformOccupied X D) :
    q.1 < Multiscale.bandCount X.length D ∧ q.2 < Multiscale.bandCount X.length D := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  have hcover : X.length ≤ Multiscale.bandCount X.length D * D := by
    simpa only [Nat.mul_comm] using Multiscale.bandCount_covers X.length D hD
  have hdiv : ∀ j, j < X.length → j / D < Multiscale.bandCount X.length D := by
    intro j hj
    exact (Nat.div_lt_iff_lt_mul hD).mpr (lt_of_lt_of_le hj hcover)
  have hkey : p.1.val < X.length := by have := p.1.isLt; omega
  obtain ⟨hlo, hhi⟩ := row_bounds_of_mem_initialGrid hp
  exact ⟨hdiv _ hkey, hdiv _ (by omega)⟩

theorem card_uniformOccupied_le {n k : ℕ} {X : List (Fin n)}
    {π : Equiv.Perm (Fin k)} (hlen : X.length = n) (hk : 2 ≤ k)
    {D : ℕ} (hD : 0 < D) (havoid : Geometry.AvoidsPermutation π (initialGrid X)) :
    (uniformOccupied X D).card ≤
      Geometry.permutationLinearConstant k * Multiscale.bandCount X.length D := by
  classical
  let O := uniformOccupied X D
  let B := Multiscale.bandCount X.length D
  have hcoords : ∀ q ∈ O, q.1 < B ∧ q.2 < B := by
    intro q hq
    exact uniformOccupied_coordinates_lt_bandCount hlen hD hq
  have hcols : (O.image Prod.fst).card ≤ B := by
    calc
      _ ≤ (Finset.range B).card := Finset.card_le_card (by
        intro j hj
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (hcoords q hq).1)
      _ = B := Finset.card_range B
  have hrows : (O.image Prod.snd).card ≤ B := by
    calc
      _ ≤ (Finset.range B).card := Finset.card_le_card (by
        intro j hj
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (hcoords q hq).2)
      _ = B := Finset.card_range B
  obtain ⟨T, hcard, hpatterns⟩ := Geometry.exists_fin_compression O B hcols hrows
  have havoidT : Geometry.AvoidsPermutation π T := by
    intro hT
    exact uniformOccupied_avoids D havoid ((hpatterns k π).mp hT)
  rw [← hcard]
  exact Geometry.card_le_permutationLinearConstant_mul_dimension hk havoidT

end DynamicallySuboptimal.Snapshot
