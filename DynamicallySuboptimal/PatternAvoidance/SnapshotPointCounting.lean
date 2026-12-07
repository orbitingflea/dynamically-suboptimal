import DynamicallySuboptimal.PatternAvoidance.RepresentativeSnapshot
import DynamicallySuboptimal.Geometry.Grid

/-!
# Counting the positive rows of a representative snapshot

A nonoriginal point without a positive predecessor is the first positive
contact at its key. In a run with strict records at all other nonoriginal
points, those other points already belong to the representative set.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

private def nonoriginalsWithoutSource {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) : Finset (Point n) :=
  S.grid.filter fun p => p ∉ initialGrid X ∧ S.previousDate p = 0

private theorem card_nonoriginalsWithoutSource_le_keyCount {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) : (nonoriginalsWithoutSource S).card ≤ n := by
  have hbefore (p q : Point n) (hp : p ∈ nonoriginalsWithoutSource S)
      (hq : q ∈ nonoriginalsWithoutSource S) (hkey : p.1 = q.1) (hrow : p.2 < q.2) :
      False := by
    have hpG := (Finset.mem_filter.mp hp).1
    have hq0 := (Finset.mem_filter.mp hq).2.2
    have hpos := (S.row_bounds p hpG).1
    have hmem : (q.1, p.2) ∈ S.grid := by
      rw [← hkey]
      exact hpG
    have hle : p.2 ≤ S.previousDate q := le_colHeightBelow_of_mem hmem hrow
    omega
  have hinj : Set.InjOn Prod.fst (↑(nonoriginalsWithoutSource S) : Set (Point n)) := by
    intro p hp q hq hkey
    rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
    · exact (hbefore p q hp hq hkey hlt).elim
    · exact Prod.ext hkey heq
    · exact (hbefore q p hq hp hkey.symm hgt).elim
  calc
    _ = ((nonoriginalsWithoutSource S).image Prod.fst).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ n := by simpa only [Fintype.card_fin] using
      (Finset.card_le_univ ((nonoriginalsWithoutSource S).image Prod.fst))

/-- A tied mark has a positive previous date and fails the strict representative test. -/
noncomputable def tiedMarks {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) :
    Finset (Point n) := by
  classical
  exact S.grid.filter fun p => p ∉ initialGrid X ∧ 0 < S.previousDate p ∧ ¬ S.IsRepresentative p

@[simp] theorem mem_tiedMarks {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {p : Point n} : p ∈ S.tiedMarks ↔
      p ∈ S.grid ∧ p ∉ initialGrid X ∧ 0 < S.previousDate p ∧ ¬ S.IsRepresentative p := by
  classical
  exact Finset.mem_filter

/-- Count strict and tied marks separately after allowing each key its first mark. -/
theorem card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks {n : ℕ}
    {X : List (Fin n)} (S : RepresentativeSnapshot X) :
    S.grid.card ≤ X.length + n + S.representatives.card + S.tiedMarks.card := by
  classical
  have hsub : S.grid ⊆ initialGrid X ∪ nonoriginalsWithoutSource S ∪
      S.representatives ∪ S.tiedMarks := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, nonoriginalsWithoutSource,
      mem_representatives, mem_tiedMarks]
    have hnonneg : 0 ≤ S.previousDate p := colHeightBelow_nonneg _ _ _
    by_cases hi : p ∈ initialGrid X
    · exact Or.inl (Or.inl (Or.inl hi))
    by_cases hrep : S.IsRepresentative p
    · exact Or.inl (Or.inr hrep)
    by_cases hpos : 0 < S.previousDate p
    · exact Or.inr ⟨hp, hi, hpos, hrep⟩
    · exact Or.inl (Or.inl (Or.inr ⟨hp, hi, by omega⟩))
  have ha := Finset.card_union_le (initialGrid X) (nonoriginalsWithoutSource S)
  have hb := Finset.card_union_le (initialGrid X ∪ nonoriginalsWithoutSource S) S.representatives
  have hc := Finset.card_union_le (initialGrid X ∪ nonoriginalsWithoutSource S ∪
    S.representatives) S.tiedMarks
  rw [card_initialGrid] at ha
  have hd := card_nonoriginalsWithoutSource_le_keyCount S
  have he := Finset.card_le_card hsub
  omega

/-- The positive-grid cost pays for at most one original per request,
at most one nonoriginal without a positive predecessor per key, and
the remaining strict representatives. -/
theorem card_grid_le_length_add_keyCount_add_representatives {n : ℕ}
    {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (hstrict : ∀ p ∈ S.grid, p ∉ initialGrid X → 0 < S.previousDate p → S.IsRepresentative p) :
    S.grid.card ≤ X.length + n + S.representatives.card := by
  have hempty : S.tiedMarks = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hg, hi, hpos, hnon⟩ := mem_tiedMarks.mp hp
    exact hnon (hstrict p hg hi hpos)
  simpa [hempty] using S.card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks

theorem card_grid_le_twice_length_add_representatives {n : ℕ}
    {X : List (Fin n)} (S : RepresentativeSnapshot X) (hlen : X.length = n)
    (hstrict : ∀ p ∈ S.grid, p ∉ initialGrid X → 0 < S.previousDate p → S.IsRepresentative p) :
    S.grid.card ≤ 2 * X.length + S.representatives.card := by
  have h := card_grid_le_length_add_keyCount_add_representatives S hstrict
  omega

/-- A snapshot has at most one point per key per input row. -/
theorem card_grid_le_keyCount_mul_length {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) : S.grid.card ≤ n * X.length := by
  let rows := (Finset.range X.length).image fun i : ℕ => ((i + 1 : ℕ) : ℤ)
  have hsub : S.grid ⊆ (Finset.univ : Finset (Fin n)) ×ˢ rows := by
    intro p hp
    obtain ⟨hlo, hhi⟩ := S.row_bounds p hp
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
    refine ⟨(p.2 - 1).toNat, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
  calc
    _ ≤ ((Finset.univ : Finset (Fin n)) ×ˢ rows).card := Finset.card_le_card hsub
    _ = n * rows.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_image_le.trans (Finset.card_range _).le)

theorem card_grid_le_length_square {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) (hlen : X.length = n) : S.grid.card ≤ X.length ^ 2 := by
  simpa only [← hlen, pow_two] using card_grid_le_keyCount_mul_length S

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
