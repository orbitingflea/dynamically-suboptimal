import DynamicallySuboptimal.PatternAvoidance.SnapshotMarkerSums
import DynamicallySuboptimal.PatternAvoidance.SnapshotDiscardCounting

/-!
# Actual marker losses before parent bundling

The occupied-source pieces are indexed by occupied parent cells. The
short-ray pieces are indexed by parent key bands, with a separate
collection for each raw-label rule.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

open DynamicallySuboptimal.Geometry

/-- Markers whose source cell contains an original after coarsening. -/
def occupiedParentSourceRepresentatives {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (D d : ℕ)
    (E : Finset (Point n)) : Finset (Point n) :=
  E.filter fun p => S.sourceCell (D * d) p ∈ uniformOccupied X (D * d)

theorem card_occupiedParentSourceRepresentatives_le {n s : ℕ}
    {X : List (Fin n)} {S : RepresentativeSnapshot X} (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (hs : 2 ≤ s) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hfactor : d ≤ Multiscale.bandCount X.length D)
    {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D false E) :
    (occupiedParentSourceRepresentatives S D d E).card ≤ markerPieceConstant s *
      (3 * permutationLinearConstant s * Multiscale.bandCount X.length D +
        S.grid.card / k +
        2 * permutationLinearConstant s * Multiscale.bandCount X.length D *
          (k * k * Multiscale.logFactor (s * 7 - 1) d)) := by
  classical
  let : NeZero s := ⟨by omega⟩
  let I := uniformOccupied X (D * d)
  let Fibre := S.representativesInSourceCell (D * d) E
  have hE' : ∀ i ∈ I, S.IsCoarseRepresentativeFamily D false (Fibre i) :=
    fun _ _ => hE.mono (Finset.filter_subset _ _)
  have hregion : ∀ i ∈ I, ∀ p ∈ Fibre i, uniformKeyBand (D * d) p.1 = i.1 :=
    fun _ _ _ hp => congrArg Prod.fst (Finset.mem_filter.mp hp).2
  have hvertexTime : ∀ i p, p ∈ Fibre i →
      (S.sourceVertex D p).1 / d = i.2 := by
    intro i p hp
    change S.sourceBand D p / d = _
    rw [← sourceBand_mul]
    exact congrArg Prod.snd (Finset.mem_filter.mp hp).2
  have hunique : ∀ i ∈ I, ∀ j ∈ I, ∀ v,
      v ∈ (Fibre i).image (S.sourceVertex D) →
      v ∈ (Fibre j).image (S.sourceVertex D) → i.1 = j.1 → i = j := by
    intro i _ j _ v hvi hvj hkey
    obtain ⟨p, hp, hpv⟩ := Finset.mem_image.mp hvi
    obtain ⟨q, hq, hqv⟩ := Finset.mem_image.mp hvj
    have htime := (hvertexTime i p hp).symm.trans ((congrArg (fun t => t.1 / d)
      (hpv.trans hqv.symm)).trans (hvertexTime j q hq))
    exact Prod.ext hkey htime
  have hsum := sum_card_coarseMarkerPieces_le π havoid hE.width_pos hd hk
    I Prod.fst Fibre (fun _ => .target) hE' hregion hregion
      (fun _ _ h => MarkerLabelRule.noConfusion h)
      (fun _ _ h => MarkerLabelRule.noConfusion h) hunique
  have hcard : (∑ i ∈ I, (Fibre i).card) = (occupiedParentSourceRepresentatives S D d E).card :=
    Finset.sum_card_fiberwise_eq_card_filter E I (S.sourceCell (D * d))
  rw [hcard] at hsum
  have hR := sum_card_child_vertices_in_occupied_parent_cells_le_of_avoids (S := S) E hlen hs havoid
    hE.width_pos hd hfactor
  have hO := card_uniformOccupied_le hlen hs (Nat.mul_pos hE.width_pos hd) havoid
  have hB := mul_parent_bandCount_le_twice_child hE.width_pos hd hfactor
  let B := Multiscale.bandCount X.length D
  let C := permutationLinearConstant s
  let L := Multiscale.logFactor (s * 7 - 1) d
  have hI : I.card * d ≤ 2 * C * B := by
    calc
      _ ≤ (C * Multiscale.bandCount X.length (D * d)) * d := Nat.mul_le_mul_right _ hO
      _ = C * (d * Multiscale.bandCount X.length (D * d)) := by ring
      _ ≤ C * (2 * B) := Nat.mul_le_mul_left _ hB
      _ = _ := by ring
  apply hsum.trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add (Nat.add_le_add_right hR _)
  calc
    I.card * (k * k * d * L) = (I.card * d) * (k * k * L) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hI

/-- Empty parent source cells with receipt outside the parent source band. -/
def lateEmptyParentRepresentatives {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (D d : ℕ)
    (E : Finset (Point n)) : Finset (Point n) :=
  E.filter fun p => S.sourceCell (D * d) p ∉ uniformOccupied X (D * d) ∧
    S.sourceBand (D * d) p < uniformTimeBand (D * d) p.2

def earlyEmptyParentRepresentatives {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (D d : ℕ)
    (E : Finset (Point n)) : Finset (Point n) :=
  E.filter fun p => S.sourceCell (D * d) p ∉ uniformOccupied X (D * d) ∧
    uniformTimeBand (D * d) p.2 = S.sourceBand (D * d) p

theorem card_earlyEmptyParentRepresentatives_le {n s : ℕ}
    {X : List (Fin n)} {S : RepresentativeSnapshot X} (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (hs : 2 ≤ s) (havoid : AvoidsPermutation π (initialGrid X))
    {D d : ℕ} (hd : 0 < d) (hfactor : d ≤ Multiscale.bandCount X.length D)
    {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D false E) :
    (earlyEmptyParentRepresentatives S D d E).card ≤
      2 * (1 + permutationLinearConstant s) * Multiscale.bandCount X.length D :=
  card_representatives_in_parent_source_time_le_of_avoids (π := π)
    (hE.mono (Finset.filter_subset _ _)) hlen hs havoid hd hfactor
    (fun _ hp => (Finset.mem_filter.mp hp).2.1)
    (fun _ hp => (Finset.mem_filter.mp hp).2.2)

theorem card_le_occupied_add_early_add_late {n : ℕ}
    {X : List (Fin n)} {S : RepresentativeSnapshot X} {D d : ℕ}
    {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D false E) :
    E.card ≤ (occupiedParentSourceRepresentatives S D d E).card +
      (earlyEmptyParentRepresentatives S D d E).card +
      (lateEmptyParentRepresentatives S D d E).card := by
  classical
  let O := occupiedParentSourceRepresentatives S D d E
  let A := earlyEmptyParentRepresentatives S D d E
  let L := lateEmptyParentRepresentatives S D d E
  have hsub : E ⊆ (O ∪ A) ∪ L := by
    intro p hp
    by_cases ho : S.sourceCell (D * d) p ∈ uniformOccupied X (D * d)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, ho⟩))
    · have hle : S.sourceBand (D * d) p ≤ uniformTimeBand (D * d) p.2 := by
        have hs := (mem_representatives.mp
          (hE.subset_representatives hp)).source_lt_receipt
        exact uniformTimeBand_monotone _ hs.le
      rcases lt_or_eq_of_le hle with hl | he
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, ho, hl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, ho, he.symm⟩))
  calc
    E.card ≤ ((O ∪ A) ∪ L).card := Finset.card_le_card hsub
    _ ≤ (O ∪ A).card + L.card := Finset.card_union_le (O ∪ A) L
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le O A) _

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
