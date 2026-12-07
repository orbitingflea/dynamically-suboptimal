import DynamicallySuboptimal.PatternAvoidance.SnapshotMarkerVirtualRows
import DynamicallySuboptimal.PatternAvoidance.MarkerLabels
import DynamicallySuboptimal.PatternAvoidance.SnapshotSevenMarkerEstimate
import DynamicallySuboptimal.PatternAvoidance.TouchedKeyCounting

/-!
# Counting actual markers in a parent key band

A piece has one parent key band and uses target bands or one of the two
raw-band rules. The estimate counts its carrying child vertices and all
exact keys touched inside their slab regions.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

open DynamicallySuboptimal.Geometry

def markerPieceTouchedCount {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (D d K : ℕ)
    (E : Finset (Point n)) : ℕ :=
  ∑ v ∈ E.image (S.sourceVertex D),
    (markerTouchedKeys S D (uniformKeyRegion n (D * d) K) v.1 v.2).card

theorem card_coarseMarkerPiece_le {n s : ℕ} [NeZero s]
    {X : List (Fin n)} {S : RepresentativeSnapshot X} (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k K : ℕ} (hd : 0 < d) (hk : 0 < k)
    {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D false E)
    (rule : MarkerLabelRule)
    (hregion : ∀ p ∈ E, uniformKeyBand (D * d) p.1 = K)
    (hlabel : ∀ p ∈ E, uniformKeyBand (D * d) (markerLabelKey X rule p) = K)
    (hsame : rule = .rawSame → ∀ p ∈ E,
      uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1)
    (hcross : rule = .rawCross → ∀ p ∈ E,
      uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1) :
    E.card ≤ markerPieceConstant s *
      ((E.image (S.sourceVertex D)).card +
        markerPieceTouchedCount S D d K E / k +
        k * k * d * Multiscale.logFactor (s * 7 - 1) d) := by
  classical
  let R := uniformKeyRegion n (D * d) K
  have hR : ∀ p ∈ E, p.1 ∈ R := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hregion p hp⟩
  let V := MarkerVirtualRows S D k R E
  let groups := fun r : V => markerRowGroups S D k R E r.val
  let M := Σ r : V, ↥(groups r)
  let column : M → Fin d := fun m => localChildBand D d K hd (markerLabelKey X rule m.2.val)
  have hrule : (∀ m : M, column m = localChildBand D d K hd m.2.val.1) ∨
      (∀ m : M, column m = localChildBand D d K hd (accessColAt X m.2.val)) := by
    cases rule
    · exact Or.inl fun _ => rfl
    · exact Or.inr fun _ => rfl
    · exact Or.inr fun _ => rfl
  have hinj : Function.Injective fun m : M => (column m, m.1) := by
    intro p q h
    have hr : p.1 = q.1 := congrArg Prod.snd h
    obtain ⟨hpE, hpr⟩ := Finset.mem_filter.mp p.2.property
    obtain ⟨hqE, hqr⟩ := Finset.mem_filter.mp q.2.property
    have hv : S.sourceVertex D p.2.val = S.sourceVertex D q.2.val := by
      have hrow := hpr.trans ((congrArg Subtype.val hr).trans hqr.symm)
      exact Prod.ext (congrArg markerRowTime hrow) (congrArg markerRowGap hrow)
    have hb := childBand_eq_of_localChildBand_eq hd (hlabel _ hpE) (hlabel _ hqE)
      (congrArg Prod.fst h)
    have heq : p.2.val = q.2.val := by
      cases rule
      · exact hE.key_band_inj _ hpE _ hqE hv hb
      · exact hE.key_band_inj _ hpE _ hqE hv
          ((hsame rfl _ hpE).symm.trans (hb.trans (hsame rfl _ hqE)))
      · by_contra hne
        exact rawBand_inj_of_crossing (hcross rfl _ hpE) (hcross rfl _ hqE)
          (hE.rays_disjoint _ hpE _ hqE hne hv) hb
    exact Sigma.ext hr ((Subtype.heq_iff_coe_eq (fun x => by rw [hr])).mpr heq)
  have hlast : Monotone (uniformBandLast D) := by
    intro a b hab
    unfold uniformBandLast
    exact_mod_cast Nat.mul_le_mul_right D (Nat.succ_le_succ hab)
  have hgeom := representativeChunkGeometry_markerVirtualRows (k := k)
    hE (uniformKeyRegion_convex n (D * d) K) hR
  have h := card_seven_markers_le hgeom hk hlast
    (localChildBand_monotone D d K hd) column hrule hinj π havoid
  have hM : Fintype.card M = E.card := by
    simp only [M, Fintype.card_sigma, Fintype.card_coe]
    exact sum_card_markerRowGroups S D k R E
  rw [hM] at h
  have hV := card_markerVirtualRows_le hE hk hR
  have hlog : (Nat.log2 d + 1) ^ (s * 7 - 1) ≤ Multiscale.logFactor (s * 7 - 1) d := by
    apply Nat.pow_le_pow_left
    simp only [Nat.log2_eq_log_two]
    have h := Nat.log_mono_right (b := 2) (show d ≤ 2 * d by omega)
    omega
  let C := columnPatternRectangularConstant (s * 2) (s * 7)
  calc
    _ ≤ (C + 1) * ((E.image (S.sourceVertex D)).card +
        markerPieceTouchedCount S D d K E / k) +
        (k * k) * (C * d * Multiscale.logFactor (s * 7 - 1) d) := by
      apply h.trans
      apply Nat.add_le_add
      · exact Nat.mul_le_mul_left _ (by simpa only [Fintype.card_coe, R, markerPieceTouchedCount] using hV)
      · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlog)
    _ ≤ _ := by
      unfold markerPieceConstant
      change _ ≤ (C + 1) * _
      conv_rhs => rw [Nat.mul_add]
      apply Nat.add_le_add_left
      calc
        (k * k) * (C * d * Multiscale.logFactor (s * 7 - 1) d) =
            C * (k * k * d * Multiscale.logFactor (s * 7 - 1) d) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ C)

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
