import DynamicallySuboptimal.PatternAvoidance.SnapshotCoarseProfile
import DynamicallySuboptimal.PatternAvoidance.UniformGridBands
import DynamicallySuboptimal.PatternAvoidance.SnapshotSevenMarkerConflicts
import Mathlib.Order.Prod.Lex.Basic

/-!
# Actual marker rows from source gaps and touched-key chunks

A finite rightward representative family is partitioned by its actual
source time band, empty-gap index and chunk of the full touched-key set.
The row geometry is proved for this construction.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

open DynamicallySuboptimal.Geometry

def markerTouchedKeys {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (D : ℕ)
    (region : Finset (Fin n)) (u g : ℕ) : Finset (Fin n) :=
  touchedKeysInSlab S.grid (uniformBandFirst D u) (uniformBandLast D u)
    (markerGapRegion X D region u g)

def markerVirtualRowId {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (D k : ℕ)
    (region : Finset (Fin n)) (p : Point n) : MarkerVirtualRowId :=
  let v := S.sourceVertex D p
  toLex (v.1, toLex (v.2, orderedChunkIndex (markerTouchedKeys S D region v.1 v.2) k p.1))

def markerVirtualRows {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (D k : ℕ)
    (region : Finset (Fin n)) (E : Finset (Point n)) : Finset MarkerVirtualRowId :=
  E.image (markerVirtualRowId S D k region)

abbrev MarkerVirtualRows {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (D k : ℕ)
    (region : Finset (Fin n)) (E : Finset (Point n)) :=
  ↥(markerVirtualRows S D k region E)

def markerRowKeys {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (D k : ℕ)
    (region : Finset (Fin n)) (r : MarkerVirtualRowId) : Finset (Fin n) :=
  orderedChunk (markerTouchedKeys S D region (markerRowTime r) (markerRowGap r))
    k (markerRowChunk r)

def markerRowGroups {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (D k : ℕ)
    (region : Finset (Fin n)) (E : Finset (Point n)) (r : MarkerVirtualRowId) : Finset (Point n) :=
  E.filter fun p => markerVirtualRowId S D k region p = r

@[simp] theorem markerRowTime_id {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (D k : ℕ)
    (region : Finset (Fin n)) (p : Point n) :
    markerRowTime (markerVirtualRowId S D k region p) = S.sourceBand D p := rfl

@[simp] theorem markerRowGap_id {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (D k : ℕ)
    (region : Finset (Fin n)) (p : Point n) :
    markerRowGap (markerVirtualRowId S D k region p) =
      (S.sourceVertex D p).2 := rfl

theorem marker_target_mem_touchedKeys {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {D : ℕ} {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D false E)
    {region : Finset (Fin n)} (hregion : ∀ p ∈ E, p.1 ∈ region)
    {p : Point n} (hp : p ∈ E) :
    p.1 ∈ markerTouchedKeys S D region (S.sourceVertex D p).1
      (S.sourceVertex D p).2 := by
  have hrep := mem_representatives.mp (hE.subset_representatives hp)
  have hbounds := uniformTimeBand_bounds hE.width_pos hrep.2.2.2.1 rfl
  apply mem_touchedKeysInSlab.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hregion p hp, hE.source_empty p hp, rfl⟩,
    S.previousDate p, hbounds.1, hbounds.2, hrep.source_mem⟩


theorem markerRowKeys_order {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {D k : ℕ}
    {region : Finset (Fin n)} {r s : MarkerVirtualRowId}
    (hrs : r < s) (ht : markerRowTime r = markerRowTime s)
    {x y : Fin n} (hx : x ∈ markerRowKeys S D k region r)
    (hy : y ∈ markerRowKeys S D k region s) : x < y := by
  have hrest : (ofLex r).2 < (ofLex s).2 := by
    rcases Prod.Lex.lt_iff.mp hrs with h | h
    · exact (lt_irrefl _ (h.trans_eq ht.symm)).elim
    · exact h.2
  rcases Prod.Lex.lt_iff.mp hrest with hgap | hchunk
  · obtain ⟨hxW, _⟩ := mem_orderedChunk.mp hx
    obtain ⟨hyW, _⟩ := mem_orderedChunk.mp hy
    have hxR := (mem_touchedKeysInSlab.mp hxW).1
    have hyR := (mem_touchedKeysInSlab.mp hyW).1
    have hxg := (Finset.mem_filter.mp hxR).2.2
    have hyg := (Finset.mem_filter.mp hyR).2.2
    have hband : uniformKeyBand D x < uniformKeyBand D y := by
      apply lt_of_gapIndex_lt (occupied := uniformOccupied X D) (D := markerRowTime r)
      rw [hxg, ht, hyg]
      exact hgap
    by_contra hnot
    have hdiv : uniformKeyBand D y ≤ uniformKeyBand D x :=
      Nat.div_le_div_right (show y.val ≤ x.val from le_of_not_gt hnot)
    omega
  · have hg : markerRowGap r = markerRowGap s := hchunk.1
    apply orderedChunk_lt_of_index_lt hx
    · simpa only [markerRowKeys, ht, hg] using hy
    · exact hchunk.2

/-- The source-gap/chunk partition of an actual family supplies every
local geometric field required by the seven-marker conflict argument. -/
theorem representativeChunkGeometry_markerVirtualRows {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {D k : ℕ} {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D false E)
    {region : Finset (Fin n)}
    (hconvex : ∀ a ∈ region, ∀ e ∈ region, ∀ x, keyBetween a e x → x ∈ region)
    (hregion : ∀ p ∈ E, p.1 ∈ region) :
    RepresentativeChunkGeometry S
      (fun r : MarkerVirtualRows S D k region E => markerRowTime r.val)
      (uniformBandFirst D) (uniformBandLast D)
      (fun r => markerRowKeys S D k region r.val)
      (fun r => markerRowGroups S D k region E r.val)
      (fun r => markerGapRegion X D region (markerRowTime r.val) (markerRowGap r.val))
      k (fun r => markerRowChunk r.val) := by
  have hrep : ∀ r p, p ∈ markerRowGroups S D k region E r →
      S.IsRepresentative p := by
    intro r p hp
    exact mem_representatives.mp
      (hE.subset_representatives (Finset.mem_filter.mp hp).1)
  have htime : ∀ r p, p ∈ markerRowGroups S D k region E r →
      S.sourceBand D p = markerRowTime r := by
    intro r p hp
    have h := congrArg markerRowTime (Finset.mem_filter.mp hp).2
    simpa only [markerRowTime_id] using h
  have hvertex : ∀ r p, p ∈ markerRowGroups S D k region E r →
      S.sourceVertex D p = (markerRowTime r, markerRowGap r) := by
    intro r p hp
    apply Prod.ext (htime r p hp)
    have h := congrArg markerRowGap (Finset.mem_filter.mp hp).2
    simpa only [markerRowGap_id] using h
  refine {
    band_order := fun _ _ h => uniformBandLast_lt_first hE.width_pos h
    representative := fun r p hp => hrep r.val p hp
    rightward := ?_
    source_bounds := ?_
    after_band := ?_
    target_in_chunk := ?_
    rays_disjoint := ?_
    chunks_disjoint := ?_
    band_mono := ?_
    first_pos := ?_
    region_convex := fun r => markerGapRegion_convex X D hconvex _ _
    chunk_eq := fun _ => rfl
    same_time_keys_order := fun r s hrs ht x hx y hy => markerRowKeys_order hrs ht hx hy }
  · intro r p hp
    have hnot : ¬p.1 < accessColAt X p := by
      have hs := hE.side p (Finset.mem_filter.mp hp).1
      simpa only [representativeSide, decide_eq_false_iff_not] using hs
    exact lt_of_le_of_ne (le_of_not_gt hnot) (hrep r.val p hp).2.2.1.symm
  · intro r p hp
    exact uniformTimeBand_bounds hE.width_pos (hrep r.val p hp).2.2.2.1 (htime r.val p hp)
  · intro r p hp
    have hpos := (S.row_bounds p (hrep r.val p hp).1).1
    have hreceipt := uniformTimeBand_bounds hE.width_pos (by omega : 0 < p.2) rfl
    have hlt := hE.receipt_after p (Finset.mem_filter.mp hp).1
    rw [htime r.val p hp] at hlt
    exact lt_of_lt_of_le (uniformBandLast_lt_first hE.width_pos hlt) hreceipt.1
  · intro r p hp
    have hpE := (Finset.mem_filter.mp hp).1
    have hid := (Finset.mem_filter.mp hp).2
    rw [← hid]
    exact mem_orderedChunk_self k (marker_target_mem_touchedKeys hE hregion hpE)
  · intro r p hp q hq hpq
    exact hE.rays_disjoint p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
      ((hvertex r.val p hp).trans (hvertex r.val q hq).symm)
  · intro r s ht hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hne with hrs | hsr
    · exact lt_irrefl x (markerRowKeys_order hrs ht hx hy)
    · exact lt_irrefl x (markerRowKeys_order hsr ht.symm hy hx)
  · intro r s hrs
    exact (Prod.Lex.toLex_le_toLex'.mp hrs).1
  · intro u
    dsimp [uniformBandFirst]
    positivity

/-- The number of constructed virtual rows is bounded by one per source
vertex and the total full touched-key budget divided by chunk size. -/
theorem card_markerVirtualRows_le {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {D k : ℕ} {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D false E)
    (hk : 0 < k) {region : Finset (Fin n)} (hregion : ∀ p ∈ E, p.1 ∈ region) :
    (markerVirtualRows S D k region E).card ≤
      (E.image (S.sourceVertex D)).card +
        (∑ v ∈ E.image (S.sourceVertex D),
          (markerTouchedKeys S D region v.1 v.2).card) / k := by
  classical
  let V := E.image (S.sourceVertex D)
  let W := fun v : ℕ × ℕ => markerTouchedKeys S D region v.1 v.2
  let M := fun v : ℕ × ℕ => (E.filter fun p => S.sourceVertex D p = v).image Prod.fst
  let C := fun v : ℕ × ℕ => (M v).image (orderedChunkIndex (W v) k)
  let R := fun v : ℕ × ℕ => (C v).image fun i => toLex (v.1, toLex (v.2, i))
  have hMW : ∀ v ∈ V, M v ⊆ W v := by
    intro v _ x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpE, hpv⟩ := Finset.mem_filter.mp hp
    simpa only [← hpv] using marker_target_mem_touchedKeys hE hregion hpE
  have hsub : markerVirtualRows S D k region E ⊆ V.biUnion R := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    let v := S.sourceVertex D p
    apply Finset.mem_biUnion.mpr
    refine ⟨v, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨orderedChunkIndex (W v) k p.1, ?_, rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨p.1, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩, rfl⟩
  calc
    _ ≤ (V.biUnion R).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ V, (R v).card := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ V, (C v).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ _ := sum_card_image_orderedChunkIndex_le V W M hk hMW


/-- The groups indexed by the constructed rows partition the input family. -/
theorem sum_card_markerRowGroups {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (D k : ℕ)
    (region : Finset (Fin n)) (E : Finset (Point n)) :
    (∑ r : MarkerVirtualRows S D k region E,
      (markerRowGroups S D k region E r.val).card) = E.card := by
  classical
  calc
    _ = ∑ r ∈ markerVirtualRows S D k region E,
        (markerRowGroups S D k region E r).card :=
      Finset.sum_coe_sort _ (fun r => (markerRowGroups S D k region E r).card)
    _ = E.card := (Finset.card_eq_sum_card_image (markerVirtualRowId S D k region) E).symm

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
