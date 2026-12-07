import DynamicallySuboptimal.PatternAvoidance.RepresentativeSnapshot
import DynamicallySuboptimal.PatternAvoidance.CoarseRepresentativeProfile

/-!
# Admissible families on a representative snapshot

Coarse cells are occupied by original requests. Source dates and the
strict representatives are taken from the snapshot. The rightward
profile is the largest admissible rightward subfamily at each width.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot


def sourceBand {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) (p : Point n) : ℕ :=
  uniformTimeBand D (S.previousDate p)

theorem sourceBand_mul {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D d : ℕ) (p : Point n) : S.sourceBand (D * d) p = S.sourceBand D p / d := by
  simp only [sourceBand, uniformTimeBand, Nat.div_div_eq_div_mul]

@[simp] theorem sourceBand_reflect {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) (p : Point n) : S.reflect.sourceBand D (reflectPoint p) = S.sourceBand D p := by
  simp only [sourceBand, previousDate_reflect]

def sourceVertex {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) (p : Point n) : ℕ × ℕ :=
  (S.sourceBand D p, gapIndex (uniformOccupied X D) (S.sourceBand D p) (uniformKeyBand D p.1))

structure IsCoarseRepresentativeFamily {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) (leftward : Bool) (E : Finset (Point n)) : Prop where
  width_pos : 0 < D
  subset_representatives : E ⊆ S.representatives
  side : ∀ p ∈ E, representativeSide X p = leftward
  source_empty : ∀ p ∈ E,
    (uniformKeyBand D p.1, S.sourceBand D p) ∉ uniformOccupied X D
  receipt_after : ∀ p ∈ E, S.sourceBand D p < uniformTimeBand D p.2
  rays_disjoint : ∀ p ∈ E, ∀ q ∈ E, p ≠ q →
    S.sourceVertex D p = S.sourceVertex D q → RepresentativeRaysDisjoint X leftward p q
  key_band_inj : ∀ p ∈ E, ∀ q ∈ E, S.sourceVertex D p = S.sourceVertex D q →
    uniformKeyBand D p.1 = uniformKeyBand D q.1 → p = q

theorem IsCoarseRepresentativeFamily.mono {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {D : ℕ} {leftward : Bool} {E E' : Finset (Point n)}
    (hE : S.IsCoarseRepresentativeFamily D leftward E) (hsub : E' ⊆ E) :
    S.IsCoarseRepresentativeFamily D leftward E' where
  width_pos := hE.width_pos
  subset_representatives := hsub.trans hE.subset_representatives
  side := fun p hp => hE.side p (hsub hp)
  source_empty := fun p hp => hE.source_empty p (hsub hp)
  receipt_after := fun p hp => hE.receipt_after p (hsub hp)
  rays_disjoint := fun p hp q hq => hE.rays_disjoint p (hsub hp) q (hsub hq)
  key_band_inj := fun p hp q hq => hE.key_band_inj p (hsub hp) q (hsub hq)

theorem empty_coarseRepresentativeFamily {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    {D : ℕ} (hD : 0 < D) (leftward : Bool) : S.IsCoarseRepresentativeFamily D leftward ∅ where
  width_pos := hD
  subset_representatives := by simp
  side := by simp
  source_empty := by simp
  receipt_after := by simp
  rays_disjoint := by simp
  key_band_inj := by simp

theorem IsCoarseRepresentativeFamily.rightward {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {D : ℕ} {E : Finset (Point n)}
    (hE : S.IsCoarseRepresentativeFamily D false E) {p : Point n} (hp : p ∈ E) :
    accessColAt X p < p.1 := by
  have hne := (mem_representatives.mp (hE.subset_representatives hp)).2.2.1
  have hnot : ¬ p.1 < accessColAt X p := by
    simpa only [representativeSide, decide_eq_false_iff_not] using hE.side p hp
  exact lt_of_le_of_ne (le_of_not_gt hnot) hne.symm

noncomputable def rightwardFamilies {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) : Finset (Finset (Point n)) := by
  classical
  exact S.representatives.powerset.filter (S.IsCoarseRepresentativeFamily D false)

theorem mem_rightwardFamilies {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {D : ℕ} {E : Finset (Point n)} :
    E ∈ S.rightwardFamilies D ↔ S.IsCoarseRepresentativeFamily D false E := by
  classical
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨Finset.mem_powerset.mpr
    h.subset_representatives, h⟩⟩

noncomputable def rightwardProfile {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) : ℝ :=
  (S.rightwardFamilies D).fold max 0 (fun E => (E.card : ℝ))

theorem rightwardProfile_nonneg {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) : 0 ≤ S.rightwardProfile D := by
  rw [rightwardProfile, Finset.le_fold_max]
  exact Or.inl le_rfl

theorem card_family_le_rightwardProfile {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {D : ℕ} {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D false E) :
    (E.card : ℝ) ≤ S.rightwardProfile D := by
  rw [rightwardProfile, Finset.le_fold_max]
  exact Or.inr ⟨E, mem_rightwardFamilies.mpr hE, le_rfl⟩

theorem rightwardProfile_le_of_bound {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {D : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ E, S.IsCoarseRepresentativeFamily D false E → (E.card : ℝ) ≤ A) :
    S.rightwardProfile D ≤ A := by
  rw [rightwardProfile, Finset.fold_max_le]
  exact ⟨hA, fun E hE => hbound E (mem_rightwardFamilies.mp hE)⟩

theorem exists_rightwardProfile_max {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    {D : ℕ} (hD : 0 < D) :
    ∃ E, S.IsCoarseRepresentativeFamily D false E ∧ (E.card : ℝ) = S.rightwardProfile D := by
  classical
  have hnonempty : (S.rightwardFamilies D).Nonempty :=
    ⟨∅, mem_rightwardFamilies.mpr (S.empty_coarseRepresentativeFamily hD false)⟩
  obtain ⟨E, hE, hmax⟩ := Finset.exists_max_image (S.rightwardFamilies D)
    (fun E => (E.card : ℝ)) hnonempty
  have hfamily := mem_rightwardFamilies.mp hE
  exact ⟨E, hfamily, le_antisymm (card_family_le_rightwardProfile hfamily)
    (rightwardProfile_le_of_bound (Nat.cast_nonneg _) (fun F hF =>
      hmax F (mem_rightwardFamilies.mpr hF)))⟩

theorem IsCoarseRepresentativeFamily.eq_empty_of_length_le {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {D : ℕ} {leftward : Bool} {E : Finset (Point n)}
    (hE : S.IsCoarseRepresentativeFamily D leftward E) (hD : X.length ≤ D) : E = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hrep := mem_representatives.mp (hE.subset_representatives hp)
  obtain ⟨hlo, hhi⟩ := S.row_bounds p hrep.1
  have hidx : (p.2 - 1).toNat < D := by omega
  have hafter := hE.receipt_after p hp
  rw [uniformTimeBand, Nat.div_eq_of_lt hidx] at hafter
  omega

theorem rightwardProfile_eq_zero_of_length_le {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) {D : ℕ} (hD : X.length ≤ D) : S.rightwardProfile D = 0 := by
  apply le_antisymm _ (S.rightwardProfile_nonneg D)
  exact rightwardProfile_le_of_bound le_rfl (fun E hE => by
    rw [hE.eq_empty_of_length_le hD]
    simp)

private theorem keyBetween_iff_unitBands {n : ℕ} (a b z : Fin n) :
    keyBetween a b z ↔
      min (uniformKeyBand 1 a) (uniformKeyBand 1 b) ≤ uniformKeyBand 1 z ∧
        uniformKeyBand 1 z ≤ max (uniformKeyBand 1 a) (uniformKeyBand 1 b) := by
  simp only [keyBetween, min_le_iff, le_max_iff, uniformKeyBand, Nat.div_one, Fin.le_def]

private theorem sameEmptyGap_one_iff {n : ℕ} (X : List (Fin n)) (D : ℕ) (a b : Fin n) :
    SameEmptyGap (uniformOccupied X 1) D (uniformKeyBand 1 a) (uniformKeyBand 1 b) ↔
      ∀ p ∈ initialGrid X, uniformTimeBand 1 p.2 = D → ¬ keyBetween a b p.1 := by
  rw [sameEmptyGap_iff_no_occupied_between]
  constructor
  · intro h p hp htime hkey
    exact h (uniformKeyBand 1 p.1) ((keyBetween_iff_unitBands a b p.1).mp hkey)
      (Finset.mem_image.mpr ⟨p, hp, Prod.ext rfl htime⟩)
  · intro h z hz hocc
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hocc
    have hzkey : uniformKeyBand 1 p.1 = z := congrArg Prod.fst heq
    rw [← hzkey] at hz
    exact h p hp (congrArg Prod.snd heq) ((keyBetween_iff_unitBands a b p.1).mpr hz)

/-- Reflection preserves the empty interval between two keys at unit
width. Each direction can use its own larger-width partitions. -/
theorem sameEmptyGap_one_reflect_iff {n : ℕ} (X : List (Fin n)) (D : ℕ)
    (a b : Fin n) :
    SameEmptyGap (uniformOccupied (X.map Fin.rev) 1) D (uniformKeyBand 1 a.rev)
        (uniformKeyBand 1 b.rev) ↔
      SameEmptyGap (uniformOccupied X 1) D (uniformKeyBand 1 a) (uniformKeyBand 1 b) := by
  rw [sameEmptyGap_one_iff, sameEmptyGap_one_iff, initialGrid_reflect]
  constructor
  · intro h p hp htime hkey
    exact h (reflectPoint p) (mem_reflectHistory.mpr hp) htime
      ((keyBetween_rev a b p.1).mpr hkey)
  · intro h p hp htime hkey
    obtain ⟨q, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    exact h q (mem_reflectHistory.mp hp) htime ((keyBetween_rev a b q.1).mp hkey)

/-- An admissible leftward unit family becomes a rightward unit family in
the reflected snapshot. The source vertex is identified by its time
band and empty gap, so reflection may change the numerical gap index. -/
theorem IsCoarseRepresentativeFamily.reflect_unit_leftward
    {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily 1 true E) :
    S.reflect.IsCoarseRepresentativeFamily 1 false (reflectHistory E) := by
  have hempty : ∀ p ∈ E, (uniformKeyBand 1 p.1.rev, S.sourceBand 1 p) ∉
      uniformOccupied (X.map Fin.rev) 1 := by
    intro p hp
    have h := hE.source_empty p hp
    exact ((sameEmptyGap_one_reflect_iff X (S.sourceBand 1 p) p.1 p.1).mpr ⟨h, h, rfl⟩).1
  have hvertex : ∀ p ∈ E, ∀ q ∈ E,
      S.reflect.sourceVertex 1 (reflectPoint p) = S.reflect.sourceVertex 1 (reflectPoint q) →
        S.sourceVertex 1 p = S.sourceVertex 1 q := by
    intro p hp q hq hv
    have ht : S.sourceBand 1 p = S.sourceBand 1 q := by
      simpa only [sourceVertex, sourceBand_reflect] using congrArg Prod.fst hv
    have hgap : SameEmptyGap (uniformOccupied (X.map Fin.rev) 1) (S.sourceBand 1 p)
        (uniformKeyBand 1 p.1.rev) (uniformKeyBand 1 q.1.rev) := by
      refine ⟨hempty p hp, ?_, ?_⟩
      · simpa only [ht] using hempty q hq
      · have h2 := congrArg Prod.snd hv
        simp only [sourceVertex, sourceBand_reflect, ht] at h2
        rw [ht]
        exact h2
    refine Prod.ext ht ?_
    simpa only [sourceVertex, ht] using ((sameEmptyGap_one_reflect_iff X
      (S.sourceBand 1 p) p.1 q.1).mp hgap).2.2
  refine ⟨hE.width_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [representatives_reflect]
    exact Finset.image_subset_image hE.subset_representatives hp
  · intro p hp
    obtain ⟨p, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    have hl : p.1 < accessColAt X p := by
      simpa only [representativeSide, decide_eq_true_eq] using hE.side p (mem_reflectHistory.mp hp)
    unfold representativeSide
    rw [accessColAt_reflect]
    simpa only [reflectPoint, Fin.rev_lt_rev, decide_eq_false_iff_not] using
      (not_lt_of_ge hl.le)
  · intro p hp
    obtain ⟨p, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    rw [sourceBand_reflect]
    exact hempty p (mem_reflectHistory.mp hp)
  · intro p hp
    obtain ⟨p, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    rw [sourceBand_reflect]
    exact hE.receipt_after p (mem_reflectHistory.mp hp)
  · intro p hp q hq hne hv
    obtain ⟨p, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    obtain ⟨q, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) q
    have hpE := mem_reflectHistory.mp hp
    have hqE := mem_reflectHistory.mp hq
    have h := hE.rays_disjoint p hpE q hqE (fun h => hne (congrArg reflectPoint h))
      (hvertex p hpE q hqE hv)
    change RightRaysDisjoint (X.map Fin.rev) (reflectPoint p) (reflectPoint q)
    unfold RightRaysDisjoint
    rw [accessColAt_reflect, accessColAt_reflect]
    simpa only [reflectPoint, Fin.rev_le_rev, RepresentativeRaysDisjoint, ite_true, or_comm] using h
  · intro p hp q hq hv hk
    obtain ⟨p, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    obtain ⟨q, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) q
    have hpE := mem_reflectHistory.mp hp
    have hqE := mem_reflectHistory.mp hq
    have hkey : p.1 = q.1 := Fin.rev_injective (Fin.ext (by
      simpa only [uniformKeyBand, Nat.div_one, reflectPoint] using hk))
    exact congrArg reflectPoint (hE.key_band_inj p hpE q hqE (hvertex p hpE q hqE hv)
      (congrArg (uniformKeyBand 1) hkey))

/-- The two directions use ordinary aligned bands in their respective
key orders. The original grid supplies the rightward part, and its key
reflection supplies the leftward part. -/
noncomputable def twoDirectionProfile {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) : ℝ :=
  S.rightwardProfile D + S.reflect.rightwardProfile D

theorem twoDirectionProfile_nonneg {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) : 0 ≤ S.twoDirectionProfile D :=
  add_nonneg (S.rightwardProfile_nonneg D) (S.reflect.rightwardProfile_nonneg D)

theorem twoDirectionProfile_eq_zero_of_length_le {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) {D : ℕ} (hD : X.length ≤ D) : S.twoDirectionProfile D = 0 := by
  unfold twoDirectionProfile
  rw [S.rightwardProfile_eq_zero_of_length_le hD,
    S.reflect.rightwardProfile_eq_zero_of_length_le (by simpa only [List.length_map] using hD)]
  exact zero_add 0

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
