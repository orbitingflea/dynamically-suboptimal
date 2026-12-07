import DynamicallySuboptimal.PatternAvoidance.IntervalBundling
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Choose

/-!
# Counting pairs and ordering parallel intervals in bundles

Disjoint intervals from a single source are ordered by the selected
endpoints of their bundles. This geometry supplies bracketing pairs.
Finite counting reduces the interior of each source class to points
that uniquely identify those events.
-/

namespace DynamicallySuboptimal.Geometry

/-- Ordering the two distinct members by an injective label gives one
orientation per unordered pair. -/
theorem card_orderedPairs {α : Type*} (S : Finset α) (f : α → ℕ)
    (hinj : Set.InjOn f (↑S : Set α)) :
    (S.offDiag.filter fun p => f p.1 < f p.2).card = S.card.choose 2 := by
  classical
  let L := S.offDiag.filter fun p => f p.1 < f p.2
  let H := S.offDiag.filter fun p => ¬ f p.1 < f p.2
  have hswap : L.card = H.card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p hp
      have ⟨hm, hlt⟩ := Finset.mem_filter.mp hp
      have ⟨h₁, h₂, hne⟩ := Finset.mem_offDiag.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h₂, h₁, hne.symm⟩,
        not_lt_of_ge hlt.le⟩
    · intro p _ q _ h
      exact congrArg Prod.swap h
    · intro p hp
      have ⟨hm, hnot⟩ := Finset.mem_filter.mp hp
      have ⟨h₁, h₂, hne⟩ := Finset.mem_offDiag.mp hm
      have hlt : f p.2 < f p.1 :=
        lt_of_le_of_ne (le_of_not_gt hnot) (fun h => hne (hinj h₁ h₂ h.symm))
      exact ⟨p.swap, Finset.mem_filter.mpr
        ⟨Finset.mem_offDiag.mpr ⟨h₂, h₁, hne.symm⟩, hlt⟩, rfl⟩
  have htotal : L.card + H.card = S.offDiag.card :=
    Finset.card_filter_add_card_filter_not _
  rw [Nat.choose_two_right, Nat.mul_sub_left_distrib, Nat.mul_one, ← Finset.offDiag_card]
  change L.card = S.offDiag.card / 2
  omega

/-- Count events arranged in ordered classes. Charge each interior
event to a point that identifies it. Each class then contributes at
most two additional events, one at each extreme. -/
theorem card_le_of_interior_charge {A B C R : Type*} [LinearOrder R]
    (events : Finset A) (labels : Finset B) (points : Finset C)
    (label : A → B) (rank : A → R) (charge : A → C → Prop)
    (hlabel : Set.MapsTo label (↑events : Set A) (↑labels : Set B))
    (hinj : Set.InjOn (fun e => (label e, rank e)) (↑events : Set A))
    (hcharge : ∀ e ∈ events,
      (∃ a ∈ events, label a = label e ∧ rank a < rank e) →
      (∃ b ∈ events, label b = label e ∧ rank e < rank b) →
      ∃ p ∈ points, charge e p)
    (hunambig : ∀ e ∈ events, ∀ f ∈ events, ∀ p, charge e p → charge f p → e = f) :
    events.card ≤ points.card + 2 * labels.card := by
  classical
  let hasPrev := fun e => ∃ a ∈ events, label a = label e ∧ rank a < rank e
  let hasNext := fun e => ∃ a ∈ events, label a = label e ∧ rank e < rank a
  let I := events.filter fun e => hasPrev e ∧ hasNext e
  let L := events.filter fun e => ¬ hasPrev e
  let H := events.filter fun e => ¬ hasNext e
  have hsub : events ⊆ I ∪ (L ∪ H) := by
    intro e he
    simp only [I, L, H, Finset.mem_union, Finset.mem_filter, he, true_and]
    by_cases hP : hasPrev e <;> by_cases hN : hasNext e <;> simp [hP, hN]
  have hL : L.card ≤ labels.card := by
    apply Finset.card_le_card_of_injOn label
    · intro e he
      exact hlabel (Finset.mem_filter.mp he).1
    · intro e he f hf h
      obtain ⟨he, heL⟩ := Finset.mem_filter.mp he
      obtain ⟨hf, hfL⟩ := Finset.mem_filter.mp hf
      rcases lt_trichotomy (rank e) (rank f) with hlt | heq | hgt
      · exact (hfL ⟨e, he, h, hlt⟩).elim
      · exact hinj he hf (Prod.ext h heq)
      · exact (heL ⟨f, hf, h.symm, hgt⟩).elim
  have hH : H.card ≤ labels.card := by
    apply Finset.card_le_card_of_injOn label
    · intro e he
      exact hlabel (Finset.mem_filter.mp he).1
    · intro e he f hf h
      obtain ⟨he, heH⟩ := Finset.mem_filter.mp he
      obtain ⟨hf, hfH⟩ := Finset.mem_filter.mp hf
      rcases lt_trichotomy (rank e) (rank f) with hlt | heq | hgt
      · exact (heH ⟨f, hf, h.symm, hlt⟩).elim
      · exact hinj he hf (Prod.ext h heq)
      · exact (hfH ⟨e, he, h, hgt⟩).elim
  have hI : I.card ≤ points.card := by
    have hwitness : ∀ e : I, ∃ p ∈ points, charge e.val p := by
      intro e
      obtain ⟨he, hpre, hpost⟩ := Finset.mem_filter.mp e.property
      exact hcharge e.val he hpre hpost
    choose witness hw hc using hwitness
    apply Finset.card_le_card_of_injective (f := fun e : I => (⟨witness e, hw e⟩ : points))
    intro e f heq
    have hp : witness e = witness f := congrArg Subtype.val heq
    exact Subtype.ext (hunambig e.val (Finset.mem_filter.mp e.property).1
      f.val (Finset.mem_filter.mp f.property).1 (witness e) (hc e) (hp.symm ▸ hc f))
  calc
    events.card ≤ (I ∪ (L ∪ H)).card := Finset.card_le_card hsub
    _ ≤ I.card + (L ∪ H).card := Finset.card_union_le _ _
    _ ≤ I.card + (L.card + H.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ points.card + 2 * labels.card := by omega

/-- A fixed input class has its endpoints strictly before the next
bundle's selected endpoint, provided its own intervals are disjoint. -/
theorem IntervalBundling.right_lt_next_chosen {ι α κ : Type*}
    [LinearOrder α] {S : Finset ι} {left right : ι → α}
    (B : IntervalBundling S left right) (source : ι → κ)
    (hdisjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → source i = source j →
      right i ≤ left j ∨ right j ≤ left i)
    {c c' i j : ι} (hi : i ∈ B.bundle c) (hj : j ∈ B.bundle c')
    (hc : right c < right c') (hsource : source i = source j) :
    right i < right c' := by
  obtain ⟨hiS, hic⟩ := IntervalBundling.mem_bundle.mp hi
  obtain ⟨hjS, hjc⟩ := IntervalBundling.mem_bundle.mp hj
  have hicontains := B.contains_assigned i hiS
  have hjcontains := B.contains_assigned j hjS
  rw [hic] at hicontains
  rw [hjc] at hjcontains
  have hij : i ≠ j := by
    intro hij
    have hcc' : c = c' := hic.symm.trans ((congrArg B.assign hij).trans hjc)
    exact (ne_of_lt hc) (congrArg right hcc')
  rcases hdisjoint i hiS j hjS hij hsource with h | h
  · exact lt_of_le_of_lt h hjcontains.1
  · have := hjcontains.2.trans (h.trans hicontains.1.le)
    exact (not_le_of_gt hc this).elim

/-- The two earlier-source neighbors bracket the current later-source
key. This proves the ordering used by the interior bundle charge. -/
theorem IntervalBundling.shared_bundle_bracket {ι α κ : Type*}
    [LinearOrder α] {S : Finset ι} {left right : ι → α}
    (B : IntervalBundling S left right) (source : ι → κ)
    (hdisjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → source i = source j →
      right i ≤ left j ∨ right j ≤ left i)
    {c₀ c₁ c₂ p₀ p₁ p₂ q₁ q₂ : ι}
    (hp₀ : p₀ ∈ B.bundle c₀) (hp₁ : p₁ ∈ B.bundle c₁)
    (hp₂ : p₂ ∈ B.bundle c₂) (hq₁ : q₁ ∈ B.bundle c₁) (hq₂ : q₂ ∈ B.bundle c₂)
    (hc₀₁ : right c₀ < right c₁) (hc₁₂ : right c₁ < right c₂)
    (hsource₀₁ : source p₀ = source p₁) (hsource₁₂ : source q₁ = source q₂) :
    right p₀ < right q₁ ∧ right q₁ < right p₂ := by
  have hleft := B.right_lt_next_chosen source hdisjoint hp₀ hp₁ hc₀₁ hsource₀₁
  have hright := B.right_lt_next_chosen source hdisjoint hq₁ hq₂ hc₁₂ hsource₁₂
  have hqcontains := (B.contains_assigned q₁ (IntervalBundling.mem_bundle.mp hq₁).1).2
  rw [(IntervalBundling.mem_bundle.mp hq₁).2] at hqcontains
  have hpcontains := (B.contains_assigned p₂ (IntervalBundling.mem_bundle.mp hp₂).1).2
  rw [(IntervalBundling.mem_bundle.mp hp₂).2] at hpcontains
  exact ⟨hleft.trans_le hqcontains, hright.trans_le hpcontains⟩

end DynamicallySuboptimal.Geometry
