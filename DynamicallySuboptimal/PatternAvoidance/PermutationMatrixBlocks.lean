import DynamicallySuboptimal.PatternAvoidance.PermutationPattern
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Ordered row-group bounds for permutation-avoiding matrices

A fixed set of `k` columns can occur in at most `k - 1` ordered row groups
of a matrix avoiding a permutation of size `k`. Choosing a `k`-column subset
in every wide row group gives the bound `(k - 1) * choose s k` for groups
using a fixed interval of `s` columns. These are the wide-block ingredients
of the Marcus--Tardos block recurrence, not the complete extremal theorem.
-/

namespace DynamicallySuboptimal.Geometry

/-- A permutation occurrence in the contraction by monotone coordinate maps
lifts to the original finite grid. Strictly distinct contracted coordinates
force strictly distinct source coordinates. -/
theorem containsPermutation_of_containsPermutation_image_monotone
    {α β γ δ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]
    {k : ℕ} {p : Equiv.Perm (Fin k)} {S : Finset (α × β)}
    {f : α → γ} {g : β → δ} (hf : Monotone f) (hg : Monotone g)
    (h : ContainsPermutation p (S.image (fun q => (f q.1, g q.2)))) :
    ContainsPermutation p S := by
  classical
  rcases h with ⟨r, c, hr, hc, hmem⟩
  have hchoices : ∀ i : Fin k, ∃ q : α × β,
      q ∈ S ∧ f q.1 = c (p i) ∧ g q.2 = r i := by
    intro i
    rcases Finset.mem_image.mp (hmem i) with ⟨q, hq, heq⟩
    exact ⟨q, hq, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  choose q hq hcq hrq using hchoices
  have hrmono : StrictMono (fun i => (q i).2) := by
    intro i j hij
    have hlt : g (q i).2 < g (q j).2 := by
      rw [hrq i, hrq j]
      exact hr hij
    apply lt_of_not_ge
    intro hji
    exact (not_le_of_gt hlt) (hg hji)
  have hcmono : StrictMono (fun j => (q (p.symm j)).1) := by
    intro i j hij
    have hlt : f (q (p.symm i)).1 < f (q (p.symm j)).1 := by
      rw [hcq (p.symm i), hcq (p.symm j), p.apply_symm_apply, p.apply_symm_apply]
      exact hc hij
    apply lt_of_not_ge
    intro hji
    exact (not_le_of_gt hlt) (hf hji)
  refine ⟨fun i => (q i).2, fun j => (q (p.symm j)).1, hrmono, hcmono, ?_⟩
  intro i
  simpa only [p.symm_apply_apply, Prod.eta] using hq i

/-- Contracting ordered row and column intervals preserves permutation
avoidance. The coordinate maps need only be monotone. -/
theorem avoidsPermutation_image_monotone
    {α β γ δ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]
    {k : ℕ} {p : Equiv.Perm (Fin k)} {S : Finset (α × β)}
    {f : α → γ} {g : β → δ} (hf : Monotone f) (hg : Monotone g)
    (havoid : AvoidsPermutation p S) :
    AvoidsPermutation p (S.image (fun q => (f q.1, g q.2))) := by
  intro h
  exact havoid (containsPermutation_of_containsPermutation_image_monotone hf hg h)

/-- Transposing a permutation-avoiding matrix exchanges the permutation
with its inverse. -/
theorem avoidsPermutation_swap_symm {k h w : ℕ} (p : Equiv.Perm (Fin k))
    (S : Finset (Fin w × Fin h)) (havoid : AvoidsPermutation p S) :
    AvoidsPermutation p.symm (S.image Prod.swap) := by
  classical
  rintro ⟨r, c, hr, hc, hmem⟩
  apply havoid
  refine ⟨c, r, hc, hr, ?_⟩
  intro i
  rcases Finset.mem_image.mp (hmem (p i)) with ⟨q, hq, hswap⟩
  have hqeq : q = (r (p i), c i) := by
    simpa only [Prod.swap_swap, Prod.swap_prod_mk, p.symm_apply_apply] using congrArg Prod.swap hswap
  rwa [hqeq] at hq

/-- If each ordered row group contains a point in every member of one fixed
`k`-column set, at most `k - 1` such groups can occur in a matrix avoiding a
permutation of size `k`. The row grouping need only be monotone. -/
theorem card_rowGroups_le_sub_one_of_common_columns
    {k h w N s : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (Fin w × Fin h))
    (havoid : AvoidsPermutation p S)
    (group : Fin h → Fin N) (hgroup : Monotone group)
    (col : Fin s ↪o Fin w) (C : Finset (Fin s)) (hC : C.card = k)
    (R : Finset (Fin N))
    (hcommon : ∀ b ∈ R, ∀ j ∈ C, ∃ r : Fin h,
      group r = b ∧ (col j, r) ∈ S) :
    R.card ≤ k - 1 := by
  classical
  have hlt : R.card < k := by
    by_contra hnot
    rcases Finset.exists_subset_card_eq (le_of_not_gt hnot) with ⟨R', hR'R, hR'⟩
    let rows := R'.orderEmbOfFin hR'
    let cols := C.orderEmbOfFin hC
    have hchoices : ∀ i : Fin k, ∃ r : Fin h,
        group r = rows i ∧ (col (cols (p i)), r) ∈ S := by
      intro i
      exact hcommon (rows i) (hR'R (Finset.orderEmbOfFin_mem R' hR' i))
        (cols (p i)) (Finset.orderEmbOfFin_mem C hC (p i))
    choose r hrgroup hrmem using hchoices
    have hrmono : StrictMono r := by
      intro i j hij
      have hgrlt : group (r i) < group (r j) := by
        rw [hrgroup i, hrgroup j]
        exact rows.strictMono hij
      apply lt_of_not_ge
      intro hji
      exact (not_le_of_gt hgrlt) (hgroup hji)
    apply havoid
    exact ⟨r, fun j => col (cols j), hrmono, col.strictMono.comp cols.strictMono, hrmem⟩
  omega

/-- The number of wide row groups in one fixed `s`-column interval is at
most `(k - 1) * choose s k` in a permutation-avoiding matrix. -/
theorem card_wide_rowGroups_le_sub_one_mul_choose
    {k h w N s : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (Fin w × Fin h))
    (havoid : AvoidsPermutation p S)
    (group : Fin h → Fin N) (hgroup : Monotone group)
    (col : Fin s ↪o Fin w) (columns : Fin N → Finset (Fin s))
    (W : Finset (Fin N))
    (hwide : ∀ b ∈ W, k ≤ (columns b).card)
    (hwitness : ∀ b ∈ W, ∀ j ∈ columns b, ∃ r : Fin h,
      group r = b ∧ (col j, r) ∈ S) :
    W.card ≤ (k - 1) * Nat.choose s k := by
  classical
  let chosen : Fin N → Finset (Fin s) := fun b =>
    if hb : b ∈ W then Classical.choose (Finset.exists_subset_card_eq (hwide b hb)) else ∅
  have hchosen : ∀ b ∈ W, chosen b ⊆ columns b ∧ (chosen b).card = k := by
    intro b hb
    simpa only [chosen, dite_eq_left hb] using
      (Classical.choose_spec (Finset.exists_subset_card_eq (hwide b hb)))
  let choices : Finset (Finset (Fin s)) := Finset.univ.powersetCard k
  have hmaps : ∀ b ∈ W, chosen b ∈ choices := by
    intro b hb
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hchosen b hb).2⟩
  have hfiber : ∀ C ∈ choices, (W.filter (fun b => chosen b = C)).card ≤ k - 1 := by
    intro C hCmem
    have hC : C.card = k := (Finset.mem_powersetCard.mp hCmem).2
    apply card_rowGroups_le_sub_one_of_common_columns p S havoid group hgroup col C hC
    intro b hb j hj
    rcases Finset.mem_filter.mp hb with ⟨hbW, hbeq⟩
    have hjchosen : j ∈ chosen b := by rwa [hbeq]
    exact hwitness b hbW j ((hchosen b hbW).1 hjchosen)
  have hcard := Finset.card_le_mul_card_image_of_maps_to hmaps (k - 1) hfiber
  simpa only [choices, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using hcard

/-- The dual bound for tall column groups in one fixed `s`-row interval. -/
theorem card_tall_colGroups_le_sub_one_mul_choose
    {k h w N s : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (Fin w × Fin h))
    (havoid : AvoidsPermutation p S)
    (group : Fin w → Fin N) (hgroup : Monotone group)
    (row : Fin s ↪o Fin h) (rows : Fin N → Finset (Fin s))
    (T : Finset (Fin N))
    (htall : ∀ b ∈ T, k ≤ (rows b).card)
    (hwitness : ∀ b ∈ T, ∀ j ∈ rows b, ∃ c : Fin w,
      group c = b ∧ (c, row j) ∈ S) :
    T.card ≤ (k - 1) * Nat.choose s k := by
  classical
  apply card_wide_rowGroups_le_sub_one_mul_choose p.symm (S.image Prod.swap)
    (avoidsPermutation_swap_symm p S havoid) group hgroup row rows T htall
  intro b hb j hj
  rcases hwitness b hb j hj with ⟨c, hcb, hmem⟩
  exact ⟨c, hcb, Finset.mem_image.mpr ⟨(c, row j), hmem, rfl⟩⟩

end DynamicallySuboptimal.Geometry
