import DynamicallySuboptimal.PatternAvoidance.SnapshotMarkerPieces
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Summing marker estimates over disjoint slab regions

Each space-time point belongs to at most one child source vertex and one parent
key band, charging full touched-key lists with distinct vertex-band pairs to
the fine grid.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

open DynamicallySuboptimal.Geometry

theorem sum_markerPieceTouchedCount_le {n : ℕ} {ι : Type*} [DecidableEq ι]
    {X : List (Fin n)} (S : RepresentativeSnapshot X) {D d : ℕ} (hD : 0 < D) (I : Finset ι) (K : ι → ℕ)
    (E : ι → Finset (Point n))
    (hunique : ∀ i ∈ I, ∀ j ∈ I, ∀ v,
      v ∈ (E i).image (S.sourceVertex D) →
      v ∈ (E j).image (S.sourceVertex D) → K i = K j → i = j) :
    (∑ i ∈ I, markerPieceTouchedCount S D d (K i) (E i)) ≤ S.grid.card := by
  classical
  let V := fun i => (E i).image (S.sourceVertex D)
  let pieces := I.sigma V
  let first := fun p : Σ _ : ι, ℕ × ℕ => uniformBandFirst D p.2.1
  let last := fun p : Σ _ : ι, ℕ × ℕ => uniformBandLast D p.2.1
  let region := fun p : Σ _ : ι, ℕ × ℕ =>
    markerGapRegion X D (uniformKeyRegion n (D * d) (K p.1)) p.2.1 p.2.2
  have h := sum_card_touchedKeysInSlab_le S.grid pieces first last region (by
    rintro ⟨i, u⟩ hi ⟨j, v⟩ hj p _ hiLo hiHi hri hjLo hjHi hrj
    have hv : u = v := markerGapBox_vertex_unique hD hri hrj hiLo hiHi hjLo hjHi
    subst v
    have hK : K i = K j := by
      have hki : uniformKeyBand (D * d) p.1 = K i :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hri).1).2
      have hkj : uniformKeyBand (D * d) p.1 = K j :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hrj).1).2
      exact hki.symm.trans hkj
    obtain ⟨hiI, hiV⟩ := Finset.mem_sigma.mp hi
    obtain ⟨hjI, hjV⟩ := Finset.mem_sigma.mp hj
    have hij := hunique i hiI j hjI u hiV hjV hK
    subst j
    rfl)
  calc
    _ = ∑ p ∈ pieces, (touchedKeysInSlab S.grid (first p) (last p) (region p)).card :=
      Finset.sum_sigma' I V (fun i v =>
        (touchedKeysInSlab S.grid (first ⟨i, v⟩) (last ⟨i, v⟩) (region ⟨i, v⟩)).card)
    _ ≤ _ := h

/-- One application per piece, with the total touched-key cost paid once
via uniqueness of vertex/band pairs. The label rule may vary by piece. -/
theorem sum_card_coarseMarkerPieces_le {n s : ℕ} [NeZero s]
    {ι : Type*} [DecidableEq ι]
    {X : List (Fin n)} {S : RepresentativeSnapshot X} (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} (hD : 0 < D) (hd : 0 < d) (hk : 0 < k)
    (I : Finset ι) (K : ι → ℕ) (E : ι → Finset (Point n)) (rule : ι → MarkerLabelRule)
    (hE : ∀ i ∈ I, S.IsCoarseRepresentativeFamily D false (E i))
    (hregion : ∀ i ∈ I, ∀ p ∈ E i, uniformKeyBand (D * d) p.1 = K i)
    (hlabel : ∀ i ∈ I, ∀ p ∈ E i, uniformKeyBand (D * d) (markerLabelKey X (rule i) p) = K i)
    (hsame : ∀ i ∈ I, rule i = .rawSame → ∀ p ∈ E i,
      uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1)
    (hcross : ∀ i ∈ I, rule i = .rawCross → ∀ p ∈ E i,
      uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1)
    (hunique : ∀ i ∈ I, ∀ j ∈ I, ∀ v,
      v ∈ (E i).image (S.sourceVertex D) →
      v ∈ (E j).image (S.sourceVertex D) → K i = K j → i = j) :
    (∑ i ∈ I, (E i).card) ≤ markerPieceConstant s *
      ((∑ i ∈ I, ((E i).image (S.sourceVertex D)).card) +
        S.grid.card / k +
        I.card * (k * k * d * Multiscale.logFactor (s * 7 - 1) d)) := by
  have hW := sum_markerPieceTouchedCount_le S (d := d) hD I K E hunique
  have hquot : (∑ i ∈ I, markerPieceTouchedCount S D d (K i) (E i) / k) ≤
      S.grid.card / k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _).trans hW
  let C := markerPieceConstant s
  let R := fun i => ((E i).image (S.sourceVertex D)).card
  let W := fun i => markerPieceTouchedCount S D d (K i) (E i) / k
  let J := k * k * d * Multiscale.logFactor (s * 7 - 1) d
  calc
    _ ≤ ∑ i ∈ I, C * (R i + W i + J) :=
      Finset.sum_le_sum fun i hi => card_coarseMarkerPiece_le π havoid hd hk (hE i hi)
        (rule i) (hregion i hi) (hlabel i hi) (hsame i hi) (hcross i hi)
    _ = C * ((∑ i ∈ I, R i) + (∑ i ∈ I, W i) + I.card * J) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left hquot _) _)

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
