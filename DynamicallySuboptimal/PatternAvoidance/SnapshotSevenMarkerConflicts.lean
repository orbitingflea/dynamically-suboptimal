import DynamicallySuboptimal.PatternAvoidance.SnapshotConflictCount
import DynamicallySuboptimal.PatternAvoidance.DatedBarrierExecution
import DynamicallySuboptimal.PatternAvoidance.SevenMarkerGeometry
import DynamicallySuboptimal.Geometry.OrderedChunks

/-!
# The local seven-marker conflict in the actual grid

Exact-key brackets follow from either uniform labeling rule. If that
bracket has no intervening original, dated barriers force both inner keys
into the outer slab's full touched-key set. Contiguity then puts them in
the same outer chunk. This proves the local conflict alternative used by
the marker-matrix estimate.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

open DynamicallySuboptimal.Geometry

/-- A source-row system whose key sets are the actual ordered chunks of
all touched keys in a convex spatial region. These fields describe the
virtual-row construction, not a conflict or cardinality assumption. -/
structure RepresentativeChunkGeometry {n : ℕ} {B V : Type*}
    [LinearOrder B] [LinearOrder V]
    {X : List (Fin n)} (S : RepresentativeSnapshot X) (band : V → B) (first last : B → ℤ)
    (keys : V → Finset (Fin n)) (groups : V → Finset (Point n))
    (region : V → Finset (Fin n)) (k : ℕ) (chunkIndex : V → ℕ) : Prop
    extends RepresentativeRowGeometry S band first last keys groups where
  band_mono : Monotone band
  first_pos : ∀ D, 0 < first D
  region_convex : ∀ r a, a ∈ region r → ∀ e, e ∈ region r →
    ∀ x, keyBetween a e x → x ∈ region r
  chunk_eq : ∀ r, keys r = orderedChunk
    (touchedKeysInSlab (S.grid) (first (band r)) (last (band r)) (region r))
    k (chunkIndex r)
  same_time_keys_order : ∀ r s, r < s → band r = band s →
    ∀ x ∈ keys r, ∀ y ∈ keys s, x < y

/-- An ordered seven-marker occurrence with no original in its outer
bracket produces an actual conflict. Both inner exact keys are proved to
belong to the outer touched-key chunk. -/
theorem seven_marker_conflict_of_no_original {n d : ℕ}
    {B V : Type*} [LinearOrder B] [LinearOrder V]
    {X : List (Fin n)} {S : RepresentativeSnapshot X} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry S band first last keys groups region k chunkIndex)
    (rows : Fin 2 → V) (hrows : StrictMono rows)
    (p : Fin 7 → Point n) (hmem : ∀ i, p i ∈ groups (rows (sevenColumnPattern i)))
    {keyBand : Fin n → Fin d} (hkeyBand : Monotone keyBand)
    (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = keyBand (p i).1) ∨
      (∀ i, labels i = keyBand (accessColAt X (p i))))
    (hempty : NoOriginalInSlab X (last (band (rows 0))) (last (band (rows 1)))
      (p 0).1 (p 5).1) :
    IsRepresentativeConflict X band last keys groups
      ⟨rows 0, rows 1, (p 2).1, (p 3).1⟩ := by
  have hright : ∀ i, accessColAt X (p i) < (p i).1 :=
    fun i => geometry.rightward _ _ (hmem i)
  have hdisj : ∀ i j, sevenColumnPattern i = sevenColumnPattern j → i ≠ j →
      RightRaysDisjoint X (p i) (p j) := by
    intro i j hpattern hij
    have hpne : p i ≠ p j := by
      intro heq
      have hleq : labels i = labels j := by
        rcases hlabel with h | h
        · rw [h i, h j, heq]
        · rw [h i, h j, heq]
      exact hij (hlabels.injective hleq)
    apply geometry.rays_disjoint _ _ (hmem i) _ _ hpne
    simpa only [hpattern] using hmem j
  obtain ⟨hAB, hBF, hFE, _, _⟩ :=
    seven_marker_bracket_of_labels X p hkeyBand labels hlabels hlabel hright hdisj
  have hp0 : p 0 ∈ groups (rows 0) := by simpa [sevenColumnPattern] using hmem 0
  have hp5 : p 5 ∈ groups (rows 0) := by simpa [sevenColumnPattern] using hmem 5
  have hp2 : p 2 ∈ groups (rows 1) := by simpa [sevenColumnPattern] using hmem 2
  have hp3 : p 3 ∈ groups (rows 1) := by simpa [sevenColumnPattern] using hmem 3
  have hA := geometry.target_in_chunk _ _ hp0
  have hE := geometry.target_in_chunk _ _ hp5
  have hB := geometry.target_in_chunk _ _ hp2
  have hrow01 := hrows (by decide : (0 : Fin 2) < 1)
  have hbands : band (rows 0) < band (rows 1) := by
    have hle := geometry.band_mono hrow01.le
    apply lt_of_le_of_ne hle
    intro heq
    have hEB := geometry.same_time_keys_order _ _ hrow01 heq _ hE _ hB
    exact (not_lt_of_ge (lt_trans hBF hFE).le) hEB
  let W := touchedKeysInSlab (S.grid)
    (first (band (rows 0))) (last (band (rows 0))) (region (rows 0))
  have hAchunk : (p 0).1 ∈ orderedChunk W k (chunkIndex (rows 0)) := by
    simpa only [geometry.chunk_eq (rows 0)] using hA
  have hEchunk : (p 5).1 ∈ orderedChunk W k (chunkIndex (rows 0)) := by
    simpa only [geometry.chunk_eq (rows 0)] using hE
  obtain ⟨hAregion, ta, htaLo, htaHi, hta⟩ :=
    mem_touchedKeysInSlab.mp (mem_orderedChunk.mp hAchunk).1
  obtain ⟨hEregion, te, hteLo, hteHi, hte⟩ :=
    mem_touchedKeysInSlab.mp (mem_orderedChunk.mp hEchunk).1
  have hpromote : ∀ x, (p 0).1 < x → x < (p 5).1 →
      (∃ g ∈ groups (rows 1), g.1 = x) → x ∈ keys (rows 0) := by
    intro x hAx hxE hxgroup
    obtain ⟨g, hg, hgkey⟩ := hxgroup
    have hrep := geometry.representative _ _ hg
    have hsource := geometry.source_bounds _ _ hg
    have hsourcePast : last (band (rows 0)) < S.previousDate g :=
      lt_of_lt_of_le (geometry.band_order _ _ hbands) hsource.1
    have hsourceMem : (x, S.previousDate g) ∈ S.grid := by
      simpa only [hgkey] using hrep.source_mem
    have hempty' : NoOriginalInSlab X (last (band (rows 0)))
        (S.previousDate g) (p 0).1 (p 5).1 := by
      intro q hq hlo hhi hbracket
      exact hempty q hq hlo (hhi.trans hsource.2) hbracket
    have htouch := exists_touch_in_earlier_slab (geometry.first_pos _) hAx hxE
      hta hte htaLo hteLo htaHi hteHi hsourceMem hsourcePast hempty'
    have hxbracket : keyBetween (p 0).1 (p 5).1 x := by
      simpa only [keyBetween, min_eq_left (lt_trans hAx hxE).le,
        max_eq_right (lt_trans hAx hxE).le] using And.intro hAx.le hxE.le
    have hxregion := geometry.region_convex _ _ hAregion _ hEregion _ hxbracket
    have hxW : x ∈ W := mem_touchedKeysInSlab.mpr ⟨hxregion, htouch⟩
    rw [geometry.chunk_eq (rows 0)]
    exact mem_orderedChunk_of_between hAchunk hEchunk hxW hAx.le hxE.le
  have hBouter := hpromote (p 2).1 hAB (lt_trans hBF hFE) ⟨p 2, hp2, rfl⟩
  have hFouter := hpromote (p 3).1 (lt_trans hAB hBF) hFE ⟨p 3, hp3, rfl⟩
  exact {
    later := hbands
    increasing := hBF
    low_outer := hBouter
    high_outer := hFouter
    low_inner := ⟨p 2, hp2, rfl⟩
    high_inner := ⟨p 3, hp3, rfl⟩
    bracket := ⟨(p 0).1, hA, (p 5).1, hE, hAB, hFE, hempty⟩ }

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
