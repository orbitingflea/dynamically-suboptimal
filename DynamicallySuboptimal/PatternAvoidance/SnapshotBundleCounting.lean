import DynamicallySuboptimal.PatternAvoidance.SnapshotBundleCharge
import DynamicallySuboptimal.PatternAvoidance.UniformGridBands
import DynamicallySuboptimal.PatternAvoidance.ContractionAccounting

/-!
# Counting the pairs in a coarsening's bundles

A bundle pair is ordered by its child source band. Interior pairs in
each parent-vertex and source-band class charge to fine-grid contacts.
The two extremes of each class account for the remaining pairs.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

open DynamicallySuboptimal.Geometry

/-- Input representatives at one parent source vertex. -/
def parentRepresentativeFibre {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (W : ℕ)
    (E : Finset (Point n)) (v : ℕ × ℕ) : Finset (Point n) :=
  E.filter fun p => S.sourceVertex W p = v

private theorem parentFibre_subset {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (W : ℕ)
    (E : Finset (Point n)) (v : ℕ × ℕ) : parentRepresentativeFibre S W E v ⊆ E :=
  Finset.filter_subset _ _

/-- An actual interval bundling in each parent source vertex. -/
structure ParentBundling {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (D d : ℕ)
    (E : Finset (Point n)) where
  atVertex : ∀ v, IntervalBundling (parentRepresentativeFibre S (D * d) E v)
    (extendedRepresentativeLeft X (D * d)) extendedRepresentativeRight
  retained : ∀ v, S.IsCoarseRepresentativeFamily (D * d) false (atVertex v).representatives
  source_inj : ∀ v c, Set.InjOn (S.sourceBand D) ((atVertex v).bundle c)

namespace ParentBundling

variable {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X} {D d : ℕ} {E : Finset (Point n)}

/-- The selected representative for an input representative's bundle. -/
def assigned (B : ParentBundling S D d E) (p : Point n) : Point n :=
  (B.atVertex (S.sourceVertex (D * d) p)).assign p

/-- The union of actual representatives retained at all parent vertices. -/
def representatives (B : ParentBundling S D d E) : Finset (Point n) :=
  E.image B.assigned

private theorem assigned_mem_atVertex (B : ParentBundling S D d E)
    {v : ℕ × ℕ} {p : Point n} (hp : p ∈ E)
    (hv : S.sourceVertex (D * d) p = v) :
    B.assigned p ∈ (B.atVertex v).representatives := by
  have heq := congrArg (fun u => (B.atVertex u).assign p) hv
  change B.assigned p = (B.atVertex v).assign p at heq
  rw [heq]
  exact (B.atVertex v).assign_mem p (Finset.mem_filter.mpr ⟨hp, hv⟩)

private theorem assigned_vertex (B : ParentBundling S D d E) {p : Point n} (hp : p ∈ E) :
    S.sourceVertex (D * d) (B.assigned p) =
      S.sourceVertex (D * d) p :=
  (Finset.mem_filter.mp ((B.atVertex _).representatives_subset
    (B.assigned_mem_atVertex hp rfl))).2

private theorem representative_atVertex (B : ParentBundling S D d E)
    {c : Point n} (hc : c ∈ B.representatives) :
    c ∈ (B.atVertex (S.sourceVertex (D * d) c)).representatives := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
  rw [B.assigned_vertex hp]
  exact B.assigned_mem_atVertex hp rfl

/-- Every retained representative comes from the original family. -/
theorem representatives_subset (B : ParentBundling S D d E) : B.representatives ⊆ E := by
  intro p hp
  exact (Finset.mem_filter.mp ((B.atVertex _).representatives_subset
    (B.representative_atVertex hp))).1

/-- The union of the retained representatives is admissible at parent width. -/
theorem admissible (B : ParentBundling S D d E) :
    S.IsCoarseRepresentativeFamily (D * d) false B.representatives := by
  refine {
    width_pos := (B.retained (0, 0)).width_pos
    subset_representatives := fun p hp => (B.retained _).subset_representatives
      (B.representative_atVertex hp)
    side := fun p hp => (B.retained _).side p (B.representative_atVertex hp)
    source_empty := fun p hp => (B.retained _).source_empty p (B.representative_atVertex hp)
    receipt_after := fun p hp => (B.retained _).receipt_after p (B.representative_atVertex hp)
    rays_disjoint := ?_
    key_band_inj := ?_ }
  · intro p hp q hq hne hv
    exact (B.retained _).rays_disjoint p (B.representative_atVertex hp)
      q (by rw [hv]; exact B.representative_atVertex hq) hne hv
  · intro p hp q hq hv hb
    exact (B.retained _).key_band_inj p (B.representative_atVertex hp)
      q (by rw [hv]; exact B.representative_atVertex hq) hv hb

/-- All input intervals assigned to a given retained representative. -/
def members (B : ParentBundling S D d E) (c : Point n) : Finset (Point n) :=
  E.filter fun p => B.assigned p = c

private theorem mem_members {B : ParentBundling S D d E} {p c : Point n} :
    p ∈ B.members c ↔ p ∈ E ∧ B.assigned p = c := Finset.mem_filter

private theorem mem_local_bundle {B : ParentBundling S D d E}
    {p c : Point n} (hm : p ∈ B.members c) :
    p ∈ (B.atVertex (S.sourceVertex (D * d) c)).bundle c := by
  have ⟨hp, ha⟩ := mem_members.mp hm
  have hv : S.sourceVertex (D * d) p =
      S.sourceVertex (D * d) c := (B.assigned_vertex hp).symm.trans (congrArg _ ha)
  have heq := congrArg (fun u => (B.atVertex u).assign p) hv
  exact Geometry.IntervalBundling.mem_bundle.mpr
    ⟨Finset.mem_filter.mpr ⟨hp, hv⟩, heq.symm.trans ha⟩

private theorem source_inj_members (B : ParentBundling S D d E) (c : Point n) :
    Set.InjOn (S.sourceBand D) (↑(B.members c) : Set (Point n)) :=
  fun _ hp _ hq h => B.source_inj _ c (mem_local_bundle hp) (mem_local_bundle hq) h

private theorem endpoint_inj (B : ParentBundling S D d E)
    {c c' : Point n} (hc : c ∈ B.representatives) (hc' : c' ∈ B.representatives)
    (hv : S.sourceVertex (D * d) c = S.sourceVertex (D * d) c')
    (hr : extendedRepresentativeRight c = extendedRepresentativeRight c') : c = c' := by
  by_contra hne
  let b := B.atVertex (S.sourceVertex (D * d) c)
  have hcB : c ∈ b.representatives := B.representative_atVertex hc
  have hs := congrArg (fun v => (B.atVertex v).representatives) hv
  change b.representatives = (B.atVertex (S.sourceVertex (D * d) c')).representatives at hs
  have hc'B : c' ∈ b.representatives := by rw [hs]; exact B.representative_atVertex hc'
  rcases b.representatives_disjoint c hcB c' hc'B hne with h | h
  · exact (not_le_of_gt (extendedRepresentative_proper X _ c')) (hr ▸ h)
  · exact (not_le_of_gt (extendedRepresentative_proper X _ c)) (hr.symm ▸ h)

end ParentBundling

/-- Apply the actual greedy bundling independently at every parent vertex. -/
theorem exists_parentBundling {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {D d : ℕ} {E : Finset (Point n)}
    (hE : S.IsCoarseRepresentativeFamily D false E) (hd : 0 < d)
    (hempty : ∀ p ∈ E,
      (uniformKeyBand (D * d) p.1, S.sourceBand (D * d) p) ∉
        uniformOccupied X (D * d))
    (hafter : ∀ p ∈ E, S.sourceBand (D * d) p < uniformTimeBand (D * d) p.2)
    (hbandInj : ∀ p ∈ E, ∀ q ∈ E,
      S.sourceVertex D p = S.sourceVertex D q →
      uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q) :
    Nonempty (ParentBundling S D d E) := by
  have hex (v : ℕ × ℕ) :=
    exists_parent_intervalBundling
      (hE.mono (parentFibre_subset S (D * d) E v)) hd
      (fun p hp => hempty p (parentFibre_subset S (D * d) E v hp))
      (fun p hp => hafter p (parentFibre_subset S (D * d) E v hp))
      (fun _ hp _ hq => (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
      (fun p hp q hq => hbandInj p (parentFibre_subset S (D * d) E v hp)
        q (parentFibre_subset S (D * d) E v hq))
  choose B hfamily hsource using hex
  exact ⟨⟨B, hfamily, hsource⟩⟩


namespace ParentBundling

variable {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X} {D d : ℕ} {E : Finset (Point n)}

/-- Each bundle pair is listed once, in increasing child source order. -/
def pairs (B : ParentBundling S D d E) : Finset (Point n × Point n) :=
  (E ×ˢ E).filter fun pq => B.assigned pq.1 = B.assigned pq.2 ∧
    S.sourceBand D pq.1 < S.sourceBand D pq.2

private theorem mem_pairs {B : ParentBundling S D d E} {pq : Point n × Point n} :
    pq ∈ B.pairs ↔ pq.1 ∈ E ∧ pq.2 ∈ E ∧ B.assigned pq.1 = B.assigned pq.2 ∧
      S.sourceBand D pq.1 < S.sourceBand D pq.2 := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, and_assoc]

private theorem same_parent_vertex (B : ParentBundling S D d E) {pq : Point n × Point n}
    (hpq : pq ∈ B.pairs) :
    S.sourceVertex (D * d) pq.1 = S.sourceVertex (D * d) pq.2 := by
  obtain ⟨hp, hq, heq, _⟩ := mem_pairs.mp hpq
  exact (B.assigned_vertex hp).symm.trans ((congrArg _ heq).trans (B.assigned_vertex hq))

private theorem card_pairs_eq_sum (B : ParentBundling S D d E) :
    B.pairs.card = ∑ c ∈ B.representatives, (B.members c).card.choose 2 := by
  classical
  have hc (c : Point n) :
      (B.pairs.filter fun p => B.assigned p.2 = c) =
        (B.members c).offDiag.filter
          (fun p => S.sourceBand D p.1 < S.sourceBand D p.2) := by
    ext p
    simp only [Finset.mem_filter, mem_pairs, Finset.mem_offDiag, mem_members]
    constructor
    · rintro ⟨⟨hp, hq, ha, hlt⟩, heq⟩
      exact ⟨⟨⟨hp, ha.trans heq⟩, ⟨hq, heq⟩,
        fun h => hlt.ne (congrArg (S.sourceBand D) h)⟩, hlt⟩
    · rintro ⟨⟨⟨hp, ha⟩, ⟨hq, heq⟩, _⟩, hlt⟩
      exact ⟨⟨hp, hq, ha.trans heq.symm, hlt⟩, heq⟩
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun p : Point n × Point n => B.assigned p.2)
    (t := B.representatives)
    (fun p hp => Finset.mem_image.mpr ⟨p.2, (mem_pairs.mp hp).2.1, rfl⟩)]
  apply Finset.sum_congr rfl
  intro c _
  rw [hc]
  exact card_orderedPairs _ _ (B.source_inj_members c)

private theorem mul_card_le (B : ParentBundling S D d E) (k : ℕ) (hk : 2 ≤ k) :
    k * E.card ≤ k * k * B.representatives.card + 4 * B.pairs.card := by
  classical
  have hsum : ∑ c ∈ B.representatives, (B.members c).card = E.card := by
    simpa only [members, representatives] using (Finset.card_eq_sum_card_image B.assigned E).symm
  rw [← hsum, B.card_pairs_eq_sum]
  exact mul_sum_bundle_sizes_le _ _ k hk

private def pairClass {X : List (Fin n)} (S : RepresentativeSnapshot X) (D d : ℕ) (pq : Point n × Point n) :
    (ℕ × ℕ) × (ℕ × ℕ) :=
  (S.sourceVertex (D * d) pq.2,
    S.sourceBand D pq.1 % d, S.sourceBand D pq.2 % d)

private def pairRank (B : ParentBundling S D d E) (pq : Point n × Point n) : ℤ :=
  extendedRepresentativeRight (B.assigned pq.2)

private theorem child_bands_eq_of_pairClass_eq (B : ParentBundling S D d E)
    {a b : Point n × Point n} (ha : a ∈ B.pairs) (hb : b ∈ B.pairs)
    (h : pairClass S D d a = pairClass S D d b) :
    S.sourceBand D a.1 = S.sourceBand D b.1 ∧
      S.sourceBand D a.2 = S.sourceBand D b.2 := by
  have hva := B.same_parent_vertex ha
  have hvb := B.same_parent_vertex hb
  have hq : S.sourceVertex (D * d) a.2 =
      S.sourceVertex (D * d) b.2 := congrArg Prod.fst h
  have hp := hva.trans (hq.trans hvb.symm)
  have hdiv₁ := congrArg Prod.fst hp
  have hdiv₂ := congrArg Prod.fst hq
  change S.sourceBand (D * d) a.1 =
    S.sourceBand (D * d) b.1 at hdiv₁
  change S.sourceBand (D * d) a.2 =
    S.sourceBand (D * d) b.2 at hdiv₂
  simp only [sourceBand_mul] at hdiv₁ hdiv₂
  have hmod₁ := congrArg (fun z => z.2.1) h
  have hmod₂ := congrArg (fun z => z.2.2) h
  simp only [pairClass] at hmod₁ hmod₂
  exact ⟨by
    calc
      _ = S.sourceBand D a.1 % d + d * (S.sourceBand D a.1 / d) :=
        (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hmod₁, hdiv₁, Nat.mod_add_div],
    by
    calc
      _ = S.sourceBand D a.2 % d + d * (S.sourceBand D a.2 / d) :=
        (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hmod₂, hdiv₂, Nat.mod_add_div]⟩

private theorem assigned_eq_of_pairClass_pairRank (B : ParentBundling S D d E)
    {a b : Point n × Point n} (ha : a ∈ B.pairs) (hb : b ∈ B.pairs)
    (hc : pairClass S D d a = pairClass S D d b) (hr : B.pairRank a = B.pairRank b) :
    B.assigned a.2 = B.assigned b.2 := by
  have haE := (mem_pairs.mp ha).2.1
  have hbE := (mem_pairs.mp hb).2.1
  exact B.endpoint_inj
    (Finset.mem_image.mpr ⟨a.2, haE, rfl⟩)
    (Finset.mem_image.mpr ⟨b.2, hbE, rfl⟩)
    ((B.assigned_vertex haE).trans ((congrArg Prod.fst hc).trans (B.assigned_vertex hbE).symm)) hr

private theorem pair_eq_of_child_bands_eq_assigned_eq (B : ParentBundling S D d E)
    {a b : Point n × Point n} (ha : a ∈ B.pairs) (hb : b ∈ B.pairs)
    (h₁ : S.sourceBand D a.1 = S.sourceBand D b.1)
    (h₂ : S.sourceBand D a.2 = S.sourceBand D b.2)
    (hc : B.assigned a.2 = B.assigned b.2) : a = b := by
  obtain ⟨ha₁, ha₂, haeq, _⟩ := mem_pairs.mp ha
  obtain ⟨hb₁, hb₂, hbeq, _⟩ := mem_pairs.mp hb
  exact Prod.ext
    (B.source_inj_members _ (mem_members.mpr ⟨ha₁, haeq⟩)
      (mem_members.mpr ⟨hb₁, hbeq.trans hc.symm⟩) h₁)
    (B.source_inj_members _ (mem_members.mpr ⟨ha₂, rfl⟩)
      (mem_members.mpr ⟨hb₂, hc.symm⟩) h₂)

private theorem pairClass_rank_injOn (B : ParentBundling S D d E) :
    Set.InjOn (fun pq => (pairClass S D d pq, B.pairRank pq))
      (↑B.pairs : Set (Point n × Point n)) := by
  intro a ha b hb heq
  have hc := congrArg Prod.fst heq
  obtain ⟨h₁, h₂⟩ := B.child_bands_eq_of_pairClass_eq ha hb hc
  exact B.pair_eq_of_child_bands_eq_assigned_eq ha hb h₁ h₂
    (B.assigned_eq_of_pairClass_pairRank ha hb hc (congrArg Prod.snd heq))

private def contactCharge {X : List (Fin n)} (S : RepresentativeSnapshot X) (D : ℕ)
    (pq : Point n × Point n) (w : Point n) : Prop :=
  w.1 = pq.2.1 ∧ uniformTimeBand D w.2 = S.sourceBand D pq.1

private theorem contactCharge_unique (B : ParentBundling S D d E)
    (hE : S.IsCoarseRepresentativeFamily D false E) (hd : 0 < d)
    (hafter : ∀ p ∈ E, S.sourceBand (D * d) p < uniformTimeBand (D * d) p.2)
    {a b : Point n × Point n} (ha : a ∈ B.pairs) (hb : b ∈ B.pairs)
    {w : Point n} (hwa : contactCharge S D a w) (hwb : contactCharge S D b w) : a = b := by
  have hca : S.sourceBand D a.1 = S.sourceBand D b.1 :=
    hwa.2.symm.trans hwb.2
  have hpar : S.sourceBand (D * d) a.2 = S.sourceBand (D * d) b.2 :=
    (congrArg Prod.fst (B.same_parent_vertex ha)).symm.trans
      ((by simpa only [sourceBand_mul] using congrArg (fun u => u / d) hca :
        S.sourceBand (D * d) a.1 = S.sourceBand (D * d) b.1).trans
        (congrArg Prod.fst (B.same_parent_vertex hb)))
  have haE := (mem_pairs.mp ha).2.1
  have hbE := (mem_pairs.mp hb).2.1
  have hrepA := mem_representatives.mp (hE.subset_representatives haE)
  have hrepB := mem_representatives.mp (hE.subset_representatives hbE)
  have hW := Nat.mul_pos hE.width_pos hd
  have hAs : S.previousDate a.2 ≤
      uniformBandLast (D * d) (S.sourceBand (D * d) a.2) :=
    (uniformTimeBand_bounds hW hrepA.2.2.2.1
    (rfl : uniformTimeBand (D * d) (S.previousDate a.2) =
      S.sourceBand (D * d) a.2)).2
  have hBs : S.previousDate b.2 ≤
      uniformBandLast (D * d) (S.sourceBand (D * d) b.2) :=
    (uniformTimeBand_bounds hW hrepB.2.2.2.1
    (rfl : uniformTimeBand (D * d) (S.previousDate b.2) =
      S.sourceBand (D * d) b.2)).2
  have hApos : 0 < a.2.2 := (Int.zero_lt_one.trans_le (S.row_bounds a.2 hrepA.1).1)
  have hBpos : 0 < b.2.2 := (Int.zero_lt_one.trans_le (S.row_bounds b.2 hrepB.1).1)
  have hAt := (uniformTimeBand_bounds hW hApos
    (rfl : uniformTimeBand (D * d) a.2.2 = _)).1
  have hBt := (uniformTimeBand_bounds hW hBpos
    (rfl : uniformTimeBand (D * d) b.2.2 = _)).1
  have hq : a.2 = b.2 := outgoing_representative_eq_of_key_eq hrepA hrepB hAs
    (by rwa [hpar]) ((uniformBandLast_lt_first hW (hafter a.2 haE)).trans_le hAt)
    (by rw [hpar]; exact (uniformBandLast_lt_first hW (hafter b.2 hbE)).trans_le hBt)
    (hwa.1.symm.trans hwb.1)
  exact B.pair_eq_of_child_bands_eq_assigned_eq ha hb hca
    (congrArg (S.sourceBand D) hq) (congrArg B.assigned hq)

private theorem noOriginalInSlab_of_parent_gap {a b q : Point n} {s t : ℤ}
    (ha : (uniformKeyBand (D * d) a.1, S.sourceBand (D * d) a) ∉
      uniformOccupied X (D * d))
    (hb : (uniformKeyBand (D * d) b.1, S.sourceBand (D * d) b) ∉
      uniformOccupied X (D * d))
    (hab : S.sourceVertex (D * d) a = S.sourceVertex (D * d) b)
    (haq : S.sourceBand (D * d) a = S.sourceBand (D * d) q)
    (hs : S.previousDate a ≤ s)
    (ht : t ≤ S.previousDate q) :
    NoOriginalInSlab X s t a.1 b.1 := by
  intro p hp hsp hpt hkey
  let W := D * d
  let u := S.sourceBand W a
  have habTime : S.sourceBand W a = S.sourceBand W b :=
    congrArg Prod.fst hab
  have hgap : SameEmptyGap (uniformOccupied X W) u
      (uniformKeyBand W a.1) (uniformKeyBand W b.1) := by
    refine ⟨ha, ?_, ?_⟩
    · change (uniformKeyBand W b.1, S.sourceBand W a) ∉ uniformOccupied X W
      rw [habTime]
      exact hb
    · have heq := congrArg Prod.snd hab
      change gapIndex (uniformOccupied X W) (S.sourceBand W a) (uniformKeyBand W a.1) =
        gapIndex (uniformOccupied X W) (S.sourceBand W b) (uniformKeyBand W b.1) at heq
      rw [← habTime] at heq
      exact heq
  have htime : uniformTimeBand W p.2 = u := by
    apply le_antisymm
    · have hh := uniformTimeBand_monotone W (hpt.trans ht)
      change uniformTimeBand W p.2 ≤ S.sourceBand W q at hh
      rwa [← haq] at hh
    · exact uniformTimeBand_monotone W (hs.trans hsp.le)
  have hlo := hkey.1
  have hhi := hkey.2
  simp only [min_le_iff, le_max_iff] at hlo hhi
  have hbetween : min (uniformKeyBand W a.1) (uniformKeyBand W b.1) ≤
      uniformKeyBand W p.1 ∧ uniformKeyBand W p.1 ≤
        max (uniformKeyBand W a.1) (uniformKeyBand W b.1) := by
    simp only [min_le_iff, le_max_iff]
    exact ⟨hlo.imp (fun h => uniformKeyBand_monotone W h) (fun h => uniformKeyBand_monotone W h),
      hhi.imp (fun h => uniformKeyBand_monotone W h) (fun h => uniformKeyBand_monotone W h)⟩
  apply (sameEmptyGap_iff_no_occupied_between _ _ _ _).mp hgap _ hbetween
  exact Finset.mem_image.mpr ⟨p, hp, Prod.ext rfl htime⟩

set_option maxHeartbeats 800000 in
private theorem exists_contactCharge (B : ParentBundling S D d E)
    (hE : S.IsCoarseRepresentativeFamily D false E) (hd : 0 < d)
    (hempty : ∀ p ∈ E,
      (uniformKeyBand (D * d) p.1, S.sourceBand (D * d) p) ∉
        uniformOccupied X (D * d))
    (hbandInj : ∀ p ∈ E, ∀ q ∈ E,
      S.sourceVertex D p = S.sourceVertex D q →
      uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q)
    {p : Point n × Point n} (hp : p ∈ B.pairs)
    (hprev : ∃ a ∈ B.pairs, pairClass S D d a = pairClass S D d p ∧ B.pairRank a < B.pairRank p)
    (hnext : ∃ b ∈ B.pairs, pairClass S D d b = pairClass S D d p ∧ B.pairRank p < B.pairRank b) :
    ∃ w ∈ S.grid, contactCharge S D p w := by
  obtain ⟨a, ha, haLab, haRank⟩ := hprev
  obtain ⟨b, hb, hbLab, hbRank⟩ := hnext
  obtain ⟨ha₁, ha₂, hae, _⟩ := mem_pairs.mp ha
  obtain ⟨hp₁, hp₂, hpe, hpl⟩ := mem_pairs.mp hp
  obtain ⟨hb₁, hb₂, hbe, _⟩ := mem_pairs.mp hb
  obtain ⟨has₁, _⟩ := B.child_bands_eq_of_pairClass_eq ha hp haLab
  obtain ⟨hbs₁, hbs₂⟩ := B.child_bands_eq_of_pairClass_eq hb hp hbLab
  let c₀ := B.assigned a.2
  let c₁ := B.assigned p.2
  let c₂ := B.assigned b.2
  let v := S.sourceVertex (D * d) p.2
  let localBundle := B.atVertex v
  have haLoc : S.sourceVertex (D * d) c₀ = v :=
    (B.assigned_vertex ha₂).trans (congrArg Prod.fst haLab)
  have hpLoc : S.sourceVertex (D * d) c₁ = v := B.assigned_vertex hp₂
  have hbLoc : S.sourceVertex (D * d) c₂ = v :=
    (B.assigned_vertex hb₂).trans (congrArg Prod.fst hbLab)
  have hlocal : ∀ x c, x ∈ B.members c →
      S.sourceVertex (D * d) c = v → x ∈ localBundle.bundle c := by
    intro x c hx hcv
    have heq := congrArg (fun u => (B.atVertex u).bundle c) hcv
    change (B.atVertex (S.sourceVertex (D * d) c)).bundle c =
      localBundle.bundle c at heq
    rw [← heq]
    exact mem_local_bundle hx
  have ham := hlocal a.1 c₀ (mem_members.mpr ⟨ha₁, hae⟩) haLoc
  have hpm := hlocal p.1 c₁ (mem_members.mpr ⟨hp₁, hpe⟩) hpLoc
  have hbm := hlocal b.1 c₂ (mem_members.mpr ⟨hb₁, hbe⟩) hbLoc
  have hpq := hlocal p.2 c₁ (mem_members.mpr ⟨hp₂, rfl⟩) hpLoc
  have hbq := hlocal b.2 c₂ (mem_members.mpr ⟨hb₂, rfl⟩) hbLoc
  have hdisj : ∀ x ∈ parentRepresentativeFibre S (D * d) E v,
      ∀ y ∈ parentRepresentativeFibre S (D * d) E v,
      x ≠ y → S.sourceBand D x = S.sourceBand D y →
      extendedRepresentativeRight x ≤ extendedRepresentativeLeft X (D * d) y ∨
        extendedRepresentativeRight y ≤ extendedRepresentativeLeft X (D * d) x := by
    intro x hx y hy hxy hsource
    obtain ⟨hxE, hxv⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyE, hyv⟩ := Finset.mem_filter.mp hy
    exact extendedRepresentative_disjoint_of_same_parent_child hE hd hempty hbandInj
      hxE hyE hxy (hxv.trans hyv.symm) hsource
  have hrepA := mem_representatives.mp (hE.subset_representatives ha₁)
  have hrepB := mem_representatives.mp (hE.subset_representatives hb₁)
  have hrepP := mem_representatives.mp (hE.subset_representatives hp₂)
  let u := S.sourceBand D p.1
  have hA := uniformTimeBand_bounds hE.width_pos hrepA.2.2.2.1 has₁
  have hB := uniformTimeBand_bounds hE.width_pos hrepB.2.2.2.1 hbs₁
  have hP := uniformTimeBand_bounds hE.width_pos hrepP.2.2.2.1
    (rfl : uniformTimeBand D (S.previousDate p.2) =
      S.sourceBand D p.2)
  have hAparent : S.sourceVertex (D * d) a.1 = v :=
    (B.same_parent_vertex ha).trans (congrArg Prod.fst haLab)
  have hBparent : S.sourceVertex (D * d) b.1 = v :=
    (B.same_parent_vertex hb).trans (congrArg Prod.fst hbLab)
  have hnorig := noOriginalInSlab_of_parent_gap (hempty a.1 ha₁) (hempty b.1 hb₁)
    (hAparent.trans hBparent.symm)
    (show S.sourceBand (D * d) a.1 =
      S.sourceBand (D * d) p.2 from congrArg Prod.fst hAparent) hA.2 le_rfl
  have hpos : 0 < uniformBandFirst D u := by unfold uniformBandFirst; positivity
  obtain ⟨t, htlo, hthi, htmem⟩ := exists_touch_of_interior_shared_bundle
    localBundle (S.sourceBand D) hdisj ham hpm hbm hpq hbq
    haRank hbRank has₁ hbs₂.symm hrepA hrepB hrepP hpos hA.1 hB.1 hA.2 hB.2
    ((uniformBandLast_lt_first hE.width_pos hpl).trans_le hP.1) hnorig
  exact ⟨(p.2.1, t), htmem, rfl, uniformTimeBand_eq_of_bounds hE.width_pos htlo hthi⟩

/-- All bundle pairs charge to actual contacts, with at most two extreme
pairs for each parent vertex and ordered child source-band pair. -/
theorem card_pairs_le (B : ParentBundling S D d E)
    (hE : S.IsCoarseRepresentativeFamily D false E) (hd : 0 < d)
    (hempty : ∀ p ∈ E,
      (uniformKeyBand (D * d) p.1, S.sourceBand (D * d) p) ∉
        uniformOccupied X (D * d))
    (hafter : ∀ p ∈ E, S.sourceBand (D * d) p < uniformTimeBand (D * d) p.2)
    (hbandInj : ∀ p ∈ E, ∀ q ∈ E,
      S.sourceVertex D p = S.sourceVertex D q →
      uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q) :
    B.pairs.card ≤ (S.grid).card +
      2 * ((E.image (S.sourceVertex (D * d))).card * (d * d)) := by
  classical
  let labels := (E.image (S.sourceVertex (D * d))) ×ˢ
    (Finset.range d ×ˢ Finset.range d)
  have hcard := card_le_of_interior_charge B.pairs labels (S.grid)
    (pairClass S D d) B.pairRank (contactCharge S D) (by
      intro p hp
      have hpE := (mem_pairs.mp hp).2.1
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p.2, hpE, rfl⟩,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd),
          Finset.mem_range.mpr (Nat.mod_lt _ hd)⟩⟩)
    B.pairClass_rank_injOn
    (fun _ hp hpast hfuture => B.exists_contactCharge hE hd hempty hbandInj hp hpast hfuture)
    (fun _ ha _ hb _ hwa hwb => B.contactCharge_unique hE hd hafter ha hb hwa hwb)
  simpa only [labels, Finset.card_product, Finset.card_range] using hcard

end ParentBundling

/-- Starting from the rightward representatives left by the concrete
grid filters, bundling retains an actual admissible parent subfamily.
Its size controls the child family up to the fine contact budget and
two boundary pairs per parent vertex and child-band pair. -/
theorem exists_coarseParentFamily_card_bound {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {D d : ℕ} {E : Finset (Point n)}
    (hE : S.IsCoarseRepresentativeFamily D false E) (hd : 0 < d)
    (hempty : ∀ p ∈ E,
      (uniformKeyBand (D * d) p.1, S.sourceBand (D * d) p) ∉
        uniformOccupied X (D * d))
    (hafter : ∀ p ∈ E, S.sourceBand (D * d) p < uniformTimeBand (D * d) p.2)
    (hbandInj : ∀ p ∈ E, ∀ q ∈ E,
      S.sourceVertex D p = S.sourceVertex D q →
      uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ E' ⊆ E, S.IsCoarseRepresentativeFamily (D * d) false E' ∧
      k * E.card ≤ k * k * E'.card +
        4 * ((S.grid).card + 2 * ((E.image (S.sourceVertex (D * d))).card *
          (d * d))) := by
  obtain ⟨B⟩ := exists_parentBundling hE hd hempty hafter hbandInj
  exact ⟨B.representatives, B.representatives_subset, B.admissible,
    (B.mul_card_le k hk).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 4 (B.card_pairs_le hE hd hempty hafter hbandInj)) _)⟩

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
