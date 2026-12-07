import DynamicallySuboptimal.PatternAvoidance.SnapshotMarkerLosses
import DynamicallySuboptimal.PatternAvoidance.SnapshotThinning

/-!
# Counting rays within a parent key band

The short rays admit two raw-label rules. Each rule is counted with one
piece per parent target band, and long rays are counted by injectivity.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

open DynamicallySuboptimal.Geometry

/-- Short rays with equal (or unequal) raw and target child bands. -/
def shortRepresentativeRays {n : ℕ} (X : List (Fin n)) (D d : ℕ)
    (E : Finset (Point n)) (sameChild : Bool) : Finset (Point n) :=
  E.filter fun p =>
    uniformKeyBand (D * d) (accessColAt X p) = uniformKeyBand (D * d) p.1 ∧
    decide (uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1) = sameChild

theorem card_shortRepresentativeRays_le {n s : ℕ} [NeZero s]
    {X : List (Fin n)} {S : RepresentativeSnapshot X} (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hfactor : d ≤ Multiscale.bandCount X.length D)
    {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D false E)
    (sameChild : Bool) :
    (shortRepresentativeRays X D d E sameChild).card ≤ markerPieceConstant s *
      ((E.image (S.childVertexParentKey D d)).card + S.grid.card / k +
        2 * Multiscale.bandCount X.length D * (k * k * Multiscale.logFactor (s * 7 - 1) d)) := by
  classical
  let F := shortRepresentativeRays X D d E sameChild
  let I := E.image (fun p => uniformKeyBand (D * d) p.1)
  let Fibre := representativesInKeyBand (D * d) F
  let rule := if sameChild then MarkerLabelRule.rawSame else MarkerLabelRule.rawCross
  have hF : F ⊆ E := Finset.filter_subset _ _
  have hS : ∀ i, Fibre i ⊆ F := fun _ => Finset.filter_subset _ _
  have hE' : ∀ i ∈ I, S.IsCoarseRepresentativeFamily D false (Fibre i) :=
    fun i _ => hE.mono ((hS i).trans hF)
  have hregion : ∀ i ∈ I, ∀ p ∈ Fibre i, uniformKeyBand (D * d) p.1 = i :=
    fun _ _ _ hp => (Finset.mem_filter.mp hp).2
  have hraw : ∀ i ∈ I, ∀ p ∈ Fibre i,
      uniformKeyBand (D * d) (accessColAt X p) = i := by
    intro i hi p hp
    exact ((Finset.mem_filter.mp (hS i hp)).2.1).trans (hregion i hi p hp)
  have hlabel : ∀ i ∈ I, ∀ p ∈ Fibre i,
      uniformKeyBand (D * d) (markerLabelKey X rule p) = i := by
    intro i hi p hp
    cases sameChild <;> exact hraw i hi p hp
  have hsame : ∀ i ∈ I, rule = .rawSame → ∀ p ∈ Fibre i,
      uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1 := by
    intro i _ hr p hp
    have heq := (Finset.mem_filter.mp (hS i hp)).2.2
    cases sameChild
    · exact MarkerLabelRule.noConfusion hr
    · exact of_decide_eq_true heq
  have hcross : ∀ i ∈ I, rule = .rawCross → ∀ p ∈ Fibre i,
      uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1 := by
    intro i _ hr p hp
    have heq := (Finset.mem_filter.mp (hS i hp)).2.2
    cases sameChild
    · exact lt_of_le_of_ne (uniformKeyBand_monotone D (hE.rightward (hF (hS i hp))).le)
        (of_decide_eq_false heq)
    · exact MarkerLabelRule.noConfusion hr
  have h := sum_card_coarseMarkerPieces_le π havoid hE.width_pos hd hk I id Fibre
    (fun _ => rule) hE' hregion hlabel hsame hcross (fun _ _ _ _ _ _ _ heq => heq)
  have hcard : (∑ i ∈ I, (Fibre i).card) = F.card := by
    calc
      _ = (F.filter fun p => uniformKeyBand (D * d) p.1 ∈ I).card :=
        Finset.sum_card_fiberwise_eq_card_filter F I (fun p => uniformKeyBand (D * d) p.1)
      _ = _ := by
        rw [Finset.filter_eq_self.mpr]
        intro p hp
        exact Finset.mem_image_of_mem _ (hF hp)
  rw [hcard] at h
  have hR := sum_card_child_vertices_in_parent_key_bands_le (D := D) (d := d)
    (S := S) hF
  have hI := mul_card_image_parent_keyBand_le hlen hE.width_pos hd hfactor E
  apply h.trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add (Nat.add_le_add_right hR _)
  let L := Multiscale.logFactor (s * 7 - 1) d
  calc
    I.card * (k * k * d * L) = (d * I.card) * (k * k * L) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hI

theorem card_representatives_le_long_add_short {n : ℕ} (X : List (Fin n)) (D d : ℕ)
    (E : Finset (Point n)) :
    E.card ≤ (E.filter fun p => uniformKeyBand (D * d) (accessColAt X p) ≠
      uniformKeyBand (D * d) p.1).card +
      (shortRepresentativeRays X D d E true).card +
      (shortRepresentativeRays X D d E false).card := by
  classical
  let L := E.filter fun p => uniformKeyBand (D * d) (accessColAt X p) ≠
    uniformKeyBand (D * d) p.1
  let Fibre := shortRepresentativeRays X D d E true
  let T := shortRepresentativeRays X D d E false
  have hsub : E ⊆ (L ∪ Fibre) ∪ T := by
    intro p hp
    by_cases hparent : uniformKeyBand (D * d) (accessColAt X p) =
        uniformKeyBand (D * d) p.1
    · by_cases hchild : uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, hparent, decide_eq_true hchild⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hparent, decide_eq_false hchild⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hparent⟩))
  calc
    E.card ≤ ((L ∪ Fibre) ∪ T).card := Finset.card_le_card hsub
    _ ≤ (L ∪ Fibre).card + T.card := Finset.card_union_le (L ∪ Fibre) T
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le L Fibre) _

theorem card_representatives_le_pair_count {n s : ℕ} [NeZero s]
    {X : List (Fin n)} {S : RepresentativeSnapshot X} (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hfactor : d ≤ Multiscale.bandCount X.length D)
    {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D false E) :
    E.card ≤ (E.image (S.childVertexParentKey D d)).card + 2 * markerPieceConstant s *
      ((E.image (S.childVertexParentKey D d)).card + S.grid.card / k +
        2 * Multiscale.bandCount X.length D * (k * k * Multiscale.logFactor (s * 7 - 1) d)) := by
  have hlong := card_long_parent_rays_le (d := d) hE
  have htrue := card_shortRepresentativeRays_le hlen π havoid hd hk hfactor hE true
  have hfalse := card_shortRepresentativeRays_le hlen π havoid hd hk hfactor hE false
  have hb := (card_representatives_le_long_add_short X D d E).trans
    (Nat.add_le_add (Nat.add_le_add hlong htrue) hfalse)
  convert hb using 1; ring

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
