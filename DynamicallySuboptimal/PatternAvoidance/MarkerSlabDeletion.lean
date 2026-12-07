import DynamicallySuboptimal.PatternAvoidance.ConflictDeletion
import DynamicallySuboptimal.PatternAvoidance.MarkerMatrixDeletion
import DynamicallySuboptimal.PatternAvoidance.SlabPatternCapture

/-!
# Marker deletion with half-open time capture

Every local pattern either captures an original point in its half-open time
slab or contains a designated conflict. After deleting same-colour conflicts,
inflation converts original permutation avoidance into a forbidden matrix
pattern.
-/

namespace DynamicallySuboptimal.Geometry

def markerPointSet {M V : Type*} [DecidableEq V] {c : ℕ}
    (S : Finset M) (row : M → V) (column : M → Fin c) : Finset (Fin c × V) :=
  S.image fun m => (column m, row m)

theorem mem_markerPointSet {M V : Type*} [DecidableEq V] {c : ℕ}
    {S : Finset M} {row : M → V} {column : M → Fin c} {j : Fin c} {r : V} :
    (j, r) ∈ markerPointSet S row column ↔
      ∃ m ∈ S, column m = j ∧ row m = r := by
  simp only [markerPointSet, Finset.mem_image, Prod.mk.injEq]

/-- The local geometric alternative supplied by one ordered pattern
occurrence. A conflict's endpoints are selected rows and its designated
marker is one of the required entries. -/
def ColumnPatternSlabCaptureOrConflict {α β V M I : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder V] [Fintype M]
    {h a c : ℕ} [NeZero h] [NeZero a]
    (Q : Fin a → Fin h) (keyBand : α → Fin c) (bandEnd : V → β)
    (originals : Finset (α × β)) (row : M → V) (column : M → Fin c)
    (edge : I → V × V) (head : I → M) : Prop :=
  ∀ (rows : Fin h → V) (cols : Fin a → Fin c),
    StrictMono rows → StrictMono cols →
    (∀ j, cols j ∈ markerColumns Finset.univ row column (rows (Q j))) →
    (∃ p ∈ originals, cols ⊥ ≤ keyBand p.1 ∧ keyBand p.1 ≤ cols ⊤ ∧
      bandEnd (rows ⊥) < p.2 ∧ p.2 ≤ bandEnd (rows ⊤)) ∨
    ∃ i, (∃ u, (edge i).1 = rows u) ∧ (∃ v, (edge i).2 = rows v) ∧
      ∃ j, column (head i) = cols j ∧ row (head i) = rows (Q j)

/-- Surjectivity of the local pattern onto its rows makes each selected
row inherit the colour of a retained marker. A surviving local
occurrence therefore cannot use the conflict alternative. -/
theorem slabCapture_conflictSurvivors {α β V M I : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder V]
    [Fintype M] [Fintype I] [DecidableEq M]
    {h a c q : ℕ} [NeZero h] [NeZero a]
    {Q : Fin a → Fin h} (hQ : Function.Surjective Q)
    {keyBand : α → Fin c} {bandEnd : V → β} {originals : Finset (α × β)}
    (row : M → V) (column : M → Fin c) (edge : I → V × V) (head : I → M)
    (hinj : Function.Injective fun m => (column m, row m))
    (hlocal : ColumnPatternSlabCaptureOrConflict Q keyBand bandEnd originals row column edge head)
    (colour : V → Fin q) (b : Fin q) :
    ColumnPatternSlabCapture Q keyBand bandEnd
      (markerPointSet (conflictSurvivors row edge head colour b) row column) originals := by
  classical
  intro rows cols hr hc hmem
  have horiginal : ∀ j, cols j ∈ markerColumns Finset.univ row column (rows (Q j)) := by
    intro j
    obtain ⟨m, _, hmcol, hmrow⟩ := mem_markerPointSet.mp (hmem j)
    exact Finset.mem_image.mpr ⟨m,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmrow⟩, hmcol⟩
  have hrowColour : ∀ u, colour (rows u) = b := by
    intro u
    obtain ⟨j, hj⟩ := hQ u
    obtain ⟨m, hm, _, hmrow⟩ := mem_markerPointSet.mp (hmem j)
    have hmc := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
    simpa only [hmrow, hj] using hmc
  rcases hlocal rows cols hr hc horiginal with hcapture | hconflict
  · exact hcapture
  · obtain ⟨i, ⟨u, hu⟩, ⟨v, hv⟩, j, hcol, hrow⟩ := hconflict
    have hi : i ∈ conflictsInColour edge colour b := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by rw [hu]; exact hrowColour u,
        by rw [hv]; exact hrowColour v⟩
    obtain ⟨m, hm, hmcol, hmrow⟩ := mem_markerPointSet.mp (hmem j)
    have heq : m = head i := hinj (Prod.ext (hmcol.trans hcol.symm) (hmrow.trans hrow.symm))
    have hdeleted : head i ∈ (conflictsInColour edge colour b).image head :=
      Finset.mem_image.mpr ⟨i, hi, rfl⟩
    exact ((Finset.mem_sdiff.mp hm).2 (heq ▸ hdeleted)).elim

/-- The marker estimate using a local half-open-time rule. All matrix
avoidance, finite colouring and deletion steps are discharged here. The
remaining hypotheses are the stated local geometry and conflict count. -/
theorem card_markers_le_of_slab_capture_or_conflict {α β V M I : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder V]
    [Fintype V] [Fintype M] [Fintype I] [DecidableEq M]
    {k h a c q : ℕ} [NeZero k] [NeZero h] [NeZero a]
    (π : Equiv.Perm (Fin k)) (Q : Fin a → Fin h) (hQ : Function.Surjective Q)
    {keyBand : α → Fin c} {bandEnd : V → β} {originals : Finset (α × β)}
    (hkey : Monotone keyBand) (hend : Monotone bandEnd)
    (havoid : AvoidsPermutation π originals)
    (row : M → V) (column : M → Fin c) (edge : I → V × V) (head : I → M)
    (hinj : Function.Injective fun m => (column m, row m))
    (hlocal : ColumnPatternSlabCaptureOrConflict Q keyBand bandEnd originals row column edge head)
    (hloop : ∀ i, (edge i).1 ≠ (edge i).2)
    (hq : 0 < q) (hconflicts : Fintype.card I ≤ q * Fintype.card V) :
    Fintype.card M ≤ (columnPatternRectangularConstant (k * h) (k * a) + 1) *
      Fintype.card V + q *
        (columnPatternRectangularConstant (k * h) (k * a) * c *
          (Nat.log2 c + 1) ^ (k * a - 1)) := by
  classical
  apply card_markers_le_of_conflict_bound row edge head hloop hq hconflicts
  intro colour b
  let S := conflictSurvivors row edge head colour b
  let rows := markersInColour (fun v : V => v) colour b
  have hcap := slabCapture_conflictSurvivors hQ row column edge head hinj hlocal colour b
  have hmatrix := avoids_columnInflation_of_slabCapture hkey hend hcap havoid
  have havoid' : AvoidsColumnPattern (columnPatternInflation π Q) rows
      (markerColumns S row column) := by
    rintro ⟨rs, cs, hrs, hcs, _, hmem⟩
    apply hmatrix
    refine ⟨rs, cs, hrs, hcs, ?_⟩
    intro j
    obtain ⟨m, hm, hmcol⟩ := Finset.mem_image.mp (hmem j)
    obtain ⟨hmS, hmrow⟩ := Finset.mem_filter.mp hm
    exact mem_markerPointSet.mpr ⟨m, hmS, hmcol, hmrow⟩
  have hrowS : ∀ m ∈ S, row m ∈ rows := by
    intro m hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2⟩
  have hweight := columnMatrixWeight_markerColumns S rows row column hinj hrowS
  have hbound := columnMatrixWeight_le_rectangular
    (Nat.mul_pos (NeZero.pos k) (NeZero.pos a)) (columnPatternInflation π Q)
    rows (markerColumns S row column) havoid'
  rw [hweight] at hbound
  calc
    S.card ≤ columnPatternRectangularConstant (k * h) (k * a) *
      (rows.card + c * (Nat.log2 c + 1) ^ (k * a - 1)) := hbound
    _ = _ := by ring

end DynamicallySuboptimal.Geometry
