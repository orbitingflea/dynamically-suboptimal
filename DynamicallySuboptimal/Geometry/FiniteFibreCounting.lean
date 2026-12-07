import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace DynamicallySuboptimal.Geometry

/-- Sum the number of distinct second labels in each first-label fibre.
This counts exactly the distinct ordered pairs of labels, even when
several source elements carry the same pair. -/
theorem sum_card_image_fibres_eq_card_pair_image {α β γ : Type*}
    [DecidableEq β] [DecidableEq γ] (S : Finset α) (f : α → β) (g : α → γ) :
    (∑ b ∈ S.image f, ((S.filter fun x => f x = b).image g).card) =
      (S.image fun x => (f x, g x)).card := by
  classical
  let P := S.image fun x => (f x, g x)
  have hproj : P.image Prod.fst = S.image f := by
    simp only [P, Finset.image_image, Function.comp_def]
  have hfibre (b : β) : ((S.filter fun x => f x = b).image g).card =
      (P.filter fun p => p.1 = b).card := by
    apply Finset.card_bij (fun y _ => (b, y))
    · intro y hy
      obtain ⟨x, hx, hgx⟩ := Finset.mem_image.mp hy
      obtain ⟨hxS, hfx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨x, hxS, Prod.ext hfx hgx⟩, rfl⟩
    · intro y _ z _ heq
      exact congrArg Prod.snd heq
    · intro p hp
      obtain ⟨hpP, hpb⟩ := Finset.mem_filter.mp hp
      obtain ⟨x, hxS, hxp⟩ := Finset.mem_image.mp hpP
      have hfx : f x = b := (congrArg Prod.fst hxp).trans hpb
      have hgx : g x = p.2 := congrArg Prod.snd hxp
      exact ⟨p.2, Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hxS, hfx⟩, hgx⟩, Prod.ext hpb.symm rfl⟩
  calc
    _ = ∑ b ∈ P.image Prod.fst, (P.filter fun p => p.1 = b).card := by
      rw [hproj]
      exact Finset.sum_congr rfl (fun b _ => hfibre b)
    _ = P.card := (Finset.card_eq_sum_card_image Prod.fst P).symm

end DynamicallySuboptimal.Geometry
