import DynamicallySuboptimal.PatternAvoidance.SnapshotSevenMarkerConflicts
import DynamicallySuboptimal.PatternAvoidance.MarkerSlabDeletion
import Mathlib.Tactic.FinCases

/-!
# Seven-marker deletion for actual representative chunks

The local capture-or-conflict rule is proved from actual touched-key
chunks. Conflict heads are actual markers at the high inner key, whose
uniqueness follows from disjoint rightward rays. The remaining inputs
are the chunk construction and injectivity of the chosen marker labels.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

open DynamicallySuboptimal.Geometry

/-- Two rightward representatives in one row cannot have the same target
key: their nonempty rays would overlap. -/
theorem representative_key_injOn {n : ℕ} {B V : Type*} [LinearOrder B]
    {X : List (Fin n)} {S : RepresentativeSnapshot X} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (geometry : RepresentativeRowGeometry S band first last keys groups)
    (r : V) : Set.InjOn Prod.fst (↑(groups r) : Set (Point n)) := by
  intro p hp q hq heq
  by_contra hne
  rcases geometry.rays_disjoint r p hp q hq hne with h | h
  · exact (not_le_of_gt (geometry.rightward r q hq)) (heq ▸ h)
  · exact (not_le_of_gt (geometry.rightward r p hp)) (heq.symm ▸ h)

/-- A conflict deletes the unique actual marker at its high inner key. -/
noncomputable def representativeConflictHead {n : ℕ} {B V : Type*}
    [LinearOrder B] [Fintype V]
    {X : List (Fin n)} {band : V → B} {last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (c : ↥(representativeConflicts X band last keys groups)) :
    Σ r : V, ↥(groups r) := by
  classical
  have hc := (Finset.mem_filter.mp c.property).2
  let p := Classical.choose hc.high_inner
  exact ⟨c.val.inner, p, (Classical.choose_spec hc.high_inner).1⟩

theorem representativeConflictHead_row {n : ℕ} {B V : Type*}
    [LinearOrder B] [Fintype V]
    {X : List (Fin n)} {band : V → B} {last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (c : ↥(representativeConflicts X band last keys groups)) :
    (representativeConflictHead c).1 = c.val.inner := rfl

theorem representativeConflictHead_key {n : ℕ} {B V : Type*}
    [LinearOrder B] [Fintype V]
    {X : List (Fin n)} {band : V → B} {last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (c : ↥(representativeConflicts X band last keys groups)) :
    (representativeConflictHead c).2.val.1 = c.val.high := by
  classical
  exact (Classical.choose_spec (Finset.mem_filter.mp c.property).2.high_inner).2

/-- Both uniform marker-label rules have the required local alternative.
The conflict alternative is proved by dated barriers, rather than being
assumed as a matrix avoidance certificate. -/
theorem seven_marker_capture_or_conflict {n d : ℕ}
    {B V : Type*} [LinearOrder B] [LinearOrder V] [Fintype V]
    {X : List (Fin n)} {S : RepresentativeSnapshot X} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry S band first last keys groups region k chunkIndex)
    {keyBand : Fin n → Fin d} (hkeyBand : Monotone keyBand)
    (column : (Σ r : V, ↥(groups r)) → Fin d)
    (hlabel : (∀ m, column m = keyBand m.2.val.1) ∨
      (∀ m, column m = keyBand (accessColAt X m.2.val))) :
    ColumnPatternSlabCaptureOrConflict sevenColumnPattern keyBand (last ∘ band)
      (initialGrid X) Sigma.fst column
      (fun c : ↥(representativeConflicts X band last keys groups) =>
        (c.val.outer, c.val.inner)) representativeConflictHead := by
  classical
  intro rows labels hrows hlabels hmem
  have hmarkers : ∀ i, ∃ m : Σ r : V, ↥(groups r),
      column m = labels i ∧ m.1 = rows (sevenColumnPattern i) := by
    intro i
    obtain ⟨m, hm, hcol⟩ := Finset.mem_image.mp (hmem i)
    exact ⟨m, hcol, (Finset.mem_filter.mp hm).2⟩
  choose m hmcol hmrow using hmarkers
  let p : Fin 7 → Point n := fun i => (m i).2.val
  have hp : ∀ i, p i ∈ groups (rows (sevenColumnPattern i)) := by
    intro i
    simpa only [← hmrow i] using (m i).2.property
  have hl : (∀ i, labels i = keyBand (p i).1) ∨
      (∀ i, labels i = keyBand (accessColAt X (p i))) := by
    rcases hlabel with h | h
    · exact Or.inl (fun i => (hmcol i).symm.trans (h (m i)))
    · exact Or.inr (fun i => (hmcol i).symm.trans (h (m i)))
  have hright : ∀ i, accessColAt X (p i) < (p i).1 :=
    fun i => geometry.rightward _ _ (hp i)
  have hdisj : ∀ i j, sevenColumnPattern i = sevenColumnPattern j → i ≠ j →
      RightRaysDisjoint X (p i) (p j) := by
    intro i j hij hne
    have hpne : p i ≠ p j := by
      intro heq
      have hleq : labels i = labels j := by
        rcases hl with h | h
        · rw [h i, h j, heq]
        · rw [h i, h j, heq]
      exact hne (hlabels.injective hleq)
    apply geometry.rays_disjoint _ _ (hp i) _ _ hpne
    simpa only [hij] using hp j
  by_cases ho : ∃ q ∈ initialGrid X,
      last (band (rows 0)) < q.2 ∧ q.2 ≤ last (band (rows 1)) ∧
      keyBetween (p 0).1 (p 5).1 q.1
  · obtain ⟨q, hq, hlo, hhi, hbr⟩ := ho
    have hb := seven_marker_bracket_band_contains X p hkeyBand labels hlabels
      hl hright hdisj hbr
    exact Or.inl ⟨q, hq, hb.1, hb.2, hlo, hhi⟩
  · have hempty : NoOriginalInSlab X (last (band (rows 0)))
        (last (band (rows 1))) (p 0).1 (p 5).1 := by
      intro q hq hlo hhi hbr
      exact ho ⟨q, hq, hlo, hhi, hbr⟩
    let c : RepresentativeConflict V n := ⟨rows 0, rows 1, (p 2).1, (p 3).1⟩
    have hc := seven_marker_conflict_of_no_original geometry rows hrows p hp
      hkeyBand labels hlabels hl hempty
    have hcS : c ∈ representativeConflicts X band last keys groups :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    let ci : ↥(representativeConflicts X band last keys groups) := ⟨c, hcS⟩
    have hhead : representativeConflictHead ci = m 3 := by
      have hr : (representativeConflictHead ci).1 = (m 3).1 := by
        simpa [representativeConflictHead_row, c, ci, sevenColumnPattern] using
          (hmrow 3).symm
      have hphead : (representativeConflictHead ci).2.val ∈ groups (rows 1) := by
        simpa only [representativeConflictHead_row, c, ci] using
          (representativeConflictHead ci).2.property
      have hp3 : p 3 ∈ groups (rows 1) := by simpa [sevenColumnPattern] using hp 3
      have heq : (representativeConflictHead ci).2.val = p 3 :=
        representative_key_injOn geometry.toRepresentativeRowGeometry (rows 1)
          hphead hp3 (representativeConflictHead_key ci)
      exact Sigma.ext hr ((Subtype.heq_iff_coe_eq (fun x => by rw [hr])).mpr heq)
    exact Or.inr ⟨ci, ⟨0, rfl⟩, ⟨1, rfl⟩, 3,
      by rw [hhead]; exact hmcol 3, by rw [hhead]; exact hmrow 3⟩

/-- Marker estimate for a chunk geometry of a representative snapshot. -/
theorem card_seven_markers_le {n d s : ℕ} [NeZero s]
    {B V : Type*} [LinearOrder B] [LinearOrder V] [Fintype V]
    {X : List (Fin n)} {S : RepresentativeSnapshot X} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry S band first last keys groups region k chunkIndex)
    (hk : 0 < k) (hlast : Monotone last)
    {keyBand : Fin n → Fin d} (hkeyBand : Monotone keyBand)
    (column : (Σ r : V, ↥(groups r)) → Fin d)
    (hlabel : (∀ m, column m = keyBand m.2.val.1) ∨
      (∀ m, column m = keyBand (accessColAt X m.2.val)))
    (hinj : Function.Injective fun m => (column m, m.1))
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X)) :
    Fintype.card (Σ r : V, ↥(groups r)) ≤
      (columnPatternRectangularConstant (s * 2) (s * 7) + 1) * Fintype.card V +
      (k * k) * (columnPatternRectangularConstant (s * 2) (s * 7) * d *
        (Nat.log2 d + 1) ^ (s * 7 - 1)) := by
  classical
  apply card_markers_le_of_slab_capture_or_conflict π sevenColumnPattern
    (by intro i; fin_cases i; exact ⟨0, rfl⟩; exact ⟨2, rfl⟩)
    hkeyBand (hlast.comp geometry.band_mono) havoid
    Sigma.fst column
    (fun c : ↥(representativeConflicts X band last keys groups) =>
      (c.val.outer, c.val.inner)) representativeConflictHead hinj
    (seven_marker_capture_or_conflict geometry hkeyBand column hlabel)
  · intro c heq
    exact (Finset.mem_filter.mp c.property).2.later.ne (congrArg band heq)
  · exact Nat.mul_pos hk hk
  · have hkeys : ∀ r, (keys r).card ≤ k := by
      intro r
      rw [geometry.chunk_eq r]
      exact card_orderedChunk_le _ hk _
    simpa only [Fintype.card_coe, Nat.mul_comm] using
      card_representativeConflicts_le geometry.toRepresentativeRowGeometry hkeys

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
