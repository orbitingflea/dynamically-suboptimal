import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Bundling finite families of intervals

Every nonempty interval here is open at its left endpoint and closed at
its right endpoint. The greedy construction chooses the smallest remaining
right endpoint and groups all intervals containing it, retaining pairwise
disjoint representative intervals.
-/

namespace DynamicallySuboptimal.Geometry

/-- A finite interval family partitioned into groups. Each group contains
the right endpoint of its selected interval; selected intervals are pairwise
disjoint. The assignment is total, with obligations only on the input family. -/
structure IntervalBundling {ι α : Type*} [LinearOrder α]
    (S : Finset ι) (left right : ι → α) where
  representatives : Finset ι
  representatives_subset : representatives ⊆ S
  assign : ι → ι
  assign_mem : ∀ i ∈ S, assign i ∈ representatives
  contains_assigned : ∀ i ∈ S, left i < right (assign i) ∧ right (assign i) ≤ right i
  representative_fixed : ∀ c ∈ representatives, assign c = c
  representatives_disjoint : ∀ c ∈ representatives, ∀ d ∈ representatives, c ≠ d →
    right c ≤ left d ∨ right d ≤ left c

/-- Greedy interval bundling exists for every finite family of nonempty
intervals. The representatives are members of the original family. -/
theorem exists_intervalBundling {ι α : Type*} [LinearOrder α]
    (S : Finset ι) (left right : ι → α)
    (hproper : ∀ i ∈ S, left i < right i) :
    Nonempty (IntervalBundling S left right) := by
  classical
  revert hproper
  induction S using Finset.strongInductionOn
  next S ih =>
    intro hproper
    by_cases hS : S = ∅
    · subst S
      exact ⟨{
        representatives := ∅
        representatives_subset := by simp
        assign := id
        assign_mem := by simp
        contains_assigned := by simp
        representative_fixed := by simp
        representatives_disjoint := by simp }⟩
    · obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image S right
        (Finset.nonempty_iff_ne_empty.mpr hS)
      let T := S.filter fun i => right c ≤ left i
      have hTsub : T ⊆ S := Finset.filter_subset _ _
      have hcT : c ∉ T := by
        intro h
        exact not_le_of_gt (hproper c hc) (Finset.mem_filter.mp h).2
      have hTss : T ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, ?_⟩
        intro heq
        apply hcT
        rw [heq]
        exact hc
      obtain ⟨B⟩ := ih T hTss (fun i hi => hproper i (hTsub hi))
      refine ⟨{
        representatives := insert c B.representatives
        representatives_subset := ?_
        assign := fun i => if i ∈ T then B.assign i else c
        assign_mem := ?_
        contains_assigned := ?_
        representative_fixed := ?_
        representatives_disjoint := ?_ }⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hc
        · exact hTsub (B.representatives_subset hi)
      · intro i hi
        by_cases hiT : i ∈ T
        · simpa only [ite_eq_left hiT] using
            Finset.mem_insert_of_mem (B.assign_mem i hiT)
        · simp only [ite_eq_right hiT, Finset.mem_insert_self]
      · intro i hi
        by_cases hiT : i ∈ T
        · simpa only [ite_eq_left hiT] using B.contains_assigned i hiT
        · have hleft : left i < right c := by
            apply lt_of_not_ge
            intro h
            exact hiT (Finset.mem_filter.mpr ⟨hi, h⟩)
          simpa only [ite_eq_right hiT] using And.intro hleft (hmin i hi)
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simp only [ite_eq_right hcT]
        · have hiT : i ∈ T := B.representatives_subset hi
          simpa only [ite_eq_left hiT] using B.representative_fixed i hi
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with rfl | hi <;>
          rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hij rfl).elim
        · exact Or.inl (Finset.mem_filter.mp (B.representatives_subset hj)).2
        · exact Or.inr (Finset.mem_filter.mp (B.representatives_subset hi)).2
        · exact B.representatives_disjoint i hi j hj hij

namespace IntervalBundling

/-- The original intervals assigned to the selected representative `c`. -/
noncomputable def bundle {ι α : Type*} [LinearOrder α]
    {S : Finset ι} {left right : ι → α} (B : IntervalBundling S left right)
    (c : ι) : Finset ι := by
  classical
  exact S.filter fun i => B.assign i = c

@[simp]
theorem mem_bundle {ι α : Type*} [LinearOrder α]
    {S : Finset ι} {left right : ι → α} {B : IntervalBundling S left right}
    {c i : ι} : i ∈ B.bundle c ↔ i ∈ S ∧ B.assign i = c := by
  classical
  simp only [bundle, Finset.mem_filter]

/-- If all intervals with the same band contain the band's first key,
the selected representatives use each band at most once. -/
theorem band_injOn {ι α κ : Type*} [LinearOrder α]
    {S : Finset ι} {left right : ι → α} (B : IntervalBundling S left right)
    (band : ι → κ) (first : κ → α)
    (hfirst : ∀ i ∈ S, left i < first (band i) ∧ first (band i) ≤ right i) :
    Set.InjOn band B.representatives := by
  intro c hc d hd heq
  by_contra hne
  obtain hcd | hdc := B.representatives_disjoint c hc d hd hne
  · have hcpoint := (hfirst c (B.representatives_subset hc)).2
    have hdpoint := (hfirst d (B.representatives_subset hd)).1
    rw [heq] at hcpoint
    exact not_lt_of_ge (hcpoint.trans hcd) hdpoint
  · have hdpoint := (hfirst d (B.representatives_subset hd)).2
    have hcpoint := (hfirst c (B.representatives_subset hc)).1
    rw [heq] at hcpoint
    exact not_lt_of_ge (hdpoint.trans hdc) hcpoint

/-- Within one bundle, an input class whose own intervals are pairwise
disjoint contributes at most one interval. This applies to child sources
whose extended intervals are disjoint. -/
theorem source_injOn_bundle {ι α κ : Type*} [LinearOrder α]
    {S : Finset ι} {left right : ι → α} (B : IntervalBundling S left right)
    (source : ι → κ)
    (hdisjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → source i = source j →
      right i ≤ left j ∨ right j ≤ left i)
    (c : ι) : Set.InjOn source (B.bundle c) := by
  intro i hi j hj hsource
  obtain ⟨hiS, hic⟩ := mem_bundle.mp hi
  obtain ⟨hjS, hjc⟩ := mem_bundle.mp hj
  by_contra hne
  obtain hij | hji := hdisjoint i hiS j hjS hne hsource
  · have hleft := (B.contains_assigned j hjS).1
    have hiright := (B.contains_assigned i hiS).2
    rw [hic] at hiright
    rw [hjc] at hleft
    exact not_lt_of_ge (hiright.trans hij) hleft
  · have hleft := (B.contains_assigned i hiS).1
    have hjright := (B.contains_assigned j hjS).2
    rw [hjc] at hjright
    rw [hic] at hleft
    exact not_lt_of_ge (hjright.trans hji) hleft

end IntervalBundling
end DynamicallySuboptimal.Geometry
