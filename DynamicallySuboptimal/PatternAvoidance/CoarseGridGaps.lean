import Mathlib.Algebra.Order.Star.Int
import DynamicallySuboptimal.Geometry.OrderedChunks

/-!
# Empty-gap indices and grid refinement

An empty key band is assigned the number of occupied bands to its left
in the same time band. Two empty bands have the same index precisely when
their closed interval is empty. This description proves that an empty
parent gap lies in one child gap in every fixed child time band.

The coordinates are generic: natural-number band indices do not require
an ambient `Fin` bound in every application.
-/

namespace DynamicallySuboptimal.Snapshot

open DynamicallySuboptimal.Geometry

def occupiedColumns {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (D : β) : Finset α :=
  (occupied.filter fun p => p.2 = D).image Prod.fst

@[simp] theorem mem_occupiedColumns {α β : Type*} [LinearOrder α] [DecidableEq β]
    {occupied : Finset (α × β)} {D : β} {x : α} :
    x ∈ occupiedColumns occupied D ↔ (x, D) ∈ occupied := by
  simp only [occupiedColumns, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hp, hb⟩, rfl⟩
    simpa only [hb] using hp
  · intro hp
    exact ⟨x, D, ⟨hp, rfl⟩, rfl⟩

/-- Number of occupied key bands strictly before the target band. -/
def gapIndex {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (D : β) (x : α) : ℕ :=
  orderedRank (occupiedColumns occupied D) x

theorem gapIndex_eq_card_filter {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (D : β) (x : α) :
    gapIndex occupied D x = (occupied.filter fun p => p.2 = D ∧ p.1 < x).card := by
  change ((occupiedColumns occupied D).filter (· < x)).card = _
  apply Finset.card_bij (fun z _ => (z, D))
  · intro z hz
    obtain ⟨hzO, hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨mem_occupiedColumns.mp hzO, rfl, hzx⟩
  · intro z _ w _ heq
    exact congrArg Prod.fst heq
  · intro p hp
    obtain ⟨hpO, hpD, hpx⟩ := Finset.mem_filter.mp hp
    have hpcol : p.1 ∈ occupiedColumns occupied D :=
      mem_occupiedColumns.mpr (by simpa only [← hpD] using hpO)
    exact ⟨p.1, Finset.mem_filter.mpr ⟨hpcol, hpx⟩, Prod.ext rfl hpD.symm⟩

theorem gapIndex_mono {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (D : β) : Monotone (gapIndex occupied D) :=
  orderedRank_mono _

private theorem no_occupied_between_of_gapIndex_eq_of_le {α β : Type*}
    [LinearOrder α] [DecidableEq β] {occupied : Finset (α × β)} {D : β} {x y : α}
    (hxy : x ≤ y) (hy : (y, D) ∉ occupied)
    (hgap : gapIndex occupied D x = gapIndex occupied D y) :
    ∀ z, (min x y ≤ z ∧ z ≤ max x y) → (z, D) ∉ occupied := by
  intro z hz hzO
  have hbounds : x ≤ z ∧ z ≤ y := by
    simpa only [min_eq_left hxy, max_eq_right hxy] using hz
  by_cases hzy : z = y
  · exact hy (hzy ▸ hzO)
  · have hzylt : z < y := lt_of_le_of_ne hbounds.2 hzy
    exact (orderedRank_eq_iff_no_mem_Ico (occupiedColumns occupied D) hxy).mp hgap
      z (mem_occupiedColumns.mpr hzO) hbounds.1 hzylt

private theorem gapIndex_eq_of_no_occupied_between {α β : Type*}
    [LinearOrder α] [DecidableEq β] {occupied : Finset (α × β)} {D : β} {x y : α}
    (hno : ∀ z, (min x y ≤ z ∧ z ≤ max x y) → (z, D) ∉ occupied) :
    gapIndex occupied D x = gapIndex occupied D y := by
  rcases le_total x y with hxy | hyx
  · apply (orderedRank_eq_iff_no_mem_Ico (occupiedColumns occupied D) hxy).mpr
    intro z hzO hxz hzy
    apply hno z
    · simpa only [min_eq_left hxy, max_eq_right hxy] using And.intro hxz (le_of_lt hzy)
    · exact mem_occupiedColumns.mp hzO
  · symm
    apply (orderedRank_eq_iff_no_mem_Ico (occupiedColumns occupied D) hyx).mpr
    intro z hzO hyz hzx
    apply hno z
    · simpa only [min_eq_right hyx, max_eq_left hyx] using And.intro hyz (le_of_lt hzx)
    · exact mem_occupiedColumns.mp hzO

/-- Two empty bands belong to the same maximal empty run. -/
def SameEmptyGap {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (D : β) (x y : α) : Prop :=
  (x, D) ∉ occupied ∧ (y, D) ∉ occupied ∧ gapIndex occupied D x = gapIndex occupied D y

theorem sameEmptyGap_iff_no_occupied_between {α β : Type*}
    [LinearOrder α] [DecidableEq β] (occupied : Finset (α × β)) (D : β) (x y : α) :
    SameEmptyGap occupied D x y ↔
      ∀ z, (min x y ≤ z ∧ z ≤ max x y) → (z, D) ∉ occupied := by
  constructor
  · rintro ⟨hx, hy, hgap⟩
    rcases le_total x y with hxy | hyx
    · exact no_occupied_between_of_gapIndex_eq_of_le hxy hy hgap
    · have hno := no_occupied_between_of_gapIndex_eq_of_le hyx hx hgap.symm
      intro z hz
      exact hno z (by simpa only [min_comm, max_comm] using hz)
  · intro hno
    exact ⟨hno x ⟨min_le_left _ _, le_max_left _ _⟩,
      hno y ⟨min_le_right _ _, le_max_right _ _⟩,
      gapIndex_eq_of_no_occupied_between hno⟩

theorem SameEmptyGap.of_between {α β : Type*} [LinearOrder α] [DecidableEq β]
    {occupied : Finset (α × β)} {D : β} {x y z : α}
    (hgap : SameEmptyGap occupied D x y) (hz : min x y ≤ z ∧ z ≤ max x y) :
    SameEmptyGap occupied D x z := by
  have hzempty := (sameEmptyGap_iff_no_occupied_between occupied D x y).mp hgap z hz
  refine ⟨hgap.1, hzempty, ?_⟩
  rcases le_total x y with hxy | hyx
  · have hbounds : x ≤ z ∧ z ≤ y := by simpa only [min_eq_left hxy, max_eq_right hxy] using hz
    have hlo := gapIndex_mono occupied D hbounds.1
    have hhi := gapIndex_mono occupied D hbounds.2
    have heq := hgap.2.2
    omega
  · have hbounds : y ≤ z ∧ z ≤ x := by simpa only [min_eq_right hyx, max_eq_left hyx] using hz
    have hlo := gapIndex_mono occupied D hbounds.1
    have hhi := gapIndex_mono occupied D hbounds.2
    have heq := hgap.2.2
    omega

theorem lt_of_gapIndex_lt {α β : Type*} [LinearOrder α] [DecidableEq β]
    {occupied : Finset (α × β)} {D : β} {x y : α}
    (hgap : gapIndex occupied D x < gapIndex occupied D y) : x < y := by
  by_contra h
  exact (not_le_of_gt hgap) (gapIndex_mono occupied D (le_of_not_gt h))

/-- Coarsening cannot put targets in the same empty parent gap unless
they lie in the same child gap of each fixed child row. The parent may
contain additional occupied cells; only preservation of child occupancy
and monotonicity of the key map are needed. -/
theorem sameEmptyGap_of_refinement {α β γ δ : Type*}
    [LinearOrder α] [DecidableEq β] [LinearOrder γ] [DecidableEq δ]
    {child : Finset (α × β)} {parent : Finset (γ × δ)}
    {D : β} {E : δ} {f : α → γ} (hf : Monotone f)
    (hcells : ∀ z, (z, D) ∈ child → (f z, E) ∈ parent)
    {x y : α} (hgap : SameEmptyGap parent E (f x) (f y)) :
    SameEmptyGap child D x y := by
  apply (sameEmptyGap_iff_no_occupied_between child D x y).mpr
  intro z hz hzO
  apply (sameEmptyGap_iff_no_occupied_between parent E (f x) (f y)).mp hgap (f z)
  · rcases hz with ⟨hl, hu⟩
    simp only [min_le_iff, le_max_iff] at hl hu ⊢
    constructor
    · rcases hl with hl | hl
      · exact Or.inl (hf hl)
      · exact Or.inr (hf hl)
    · rcases hu with hu | hu
      · exact Or.inl (hf hu)
      · exact Or.inr (hf hu)
  · exact hcells z hzO

theorem sameEmptyGap_of_image_refinement {α β γ δ : Type*}
    [LinearOrder α] [DecidableEq β] [LinearOrder γ] [DecidableEq δ]
    (occupied : Finset (α × β)) (f : α → γ) (g : β → δ) (hf : Monotone f)
    {D : β} {x y : α}
    (hgap : SameEmptyGap (occupied.image fun p => (f p.1, g p.2)) (g D) (f x) (f y)) :
    SameEmptyGap occupied D x y := by
  apply sameEmptyGap_of_refinement hf ?_ hgap
  intro z hz
  exact Finset.mem_image.mpr ⟨(z, D), hz, rfl⟩

end DynamicallySuboptimal.Snapshot
