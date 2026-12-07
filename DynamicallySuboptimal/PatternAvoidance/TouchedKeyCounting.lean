import DynamicallySuboptimal.PatternAvoidance.DatedBarrierExecution
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Charging touched-key sets to the fine grid

If slab-region pieces occupy disjoint subsets of spacetime, their total
number of touched keys is at most the number of fine-grid points. The
pieces may have different time slabs and spatial regions.
-/

namespace DynamicallySuboptimal.Snapshot

theorem card_touchedKeysInSlab_le {n : ℕ} (G : History n) (lo hi : ℤ)
    (region : Finset (Fin n)) :
    (touchedKeysInSlab G lo hi region).card ≤
      (G.filter fun p => lo ≤ p.2 ∧ p.2 ≤ hi ∧ p.1 ∈ region).card := by
  classical
  let box := G.filter fun p => lo ≤ p.2 ∧ p.2 ≤ hi ∧ p.1 ∈ region
  have heq : touchedKeysInSlab G lo hi region = box.image Prod.fst := by
    ext x
    rw [mem_touchedKeysInSlab]
    simp only [Finset.mem_image, box, Finset.mem_filter]
    constructor
    · rintro ⟨hx, t, hlo, hhi, hmem⟩
      exact ⟨(x, t), ⟨hmem, hlo, hhi, hx⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hlo, hhi, hx⟩, hkey⟩
      exact ⟨hkey ▸ hx, p.2, hlo, hhi, by simpa only [← hkey] using hp⟩
  rw [heq]
  exact Finset.card_image_le

/-- A concrete uniqueness condition for a slab and spatial region
charges every touched key in every piece to a different fine-grid point.
It assumes no cardinality inequality. -/
theorem sum_card_touchedKeysInSlab_le {n : ℕ} {J : Type*} [DecidableEq J]
    (G : History n) (pieces : Finset J) (first last : J → ℤ)
    (region : J → Finset (Fin n))
    (hunique : ∀ i ∈ pieces, ∀ j ∈ pieces, ∀ p ∈ G,
      first i ≤ p.2 → p.2 ≤ last i → p.1 ∈ region i →
      first j ≤ p.2 → p.2 ≤ last j → p.1 ∈ region j → i = j) :
    (∑ i ∈ pieces, (touchedKeysInSlab G (first i) (last i) (region i)).card) ≤ G.card := by
  classical
  let box := fun i => G.filter fun p => first i ≤ p.2 ∧ p.2 ≤ last i ∧ p.1 ∈ region i
  have hdisj : (↑pieces : Set J).PairwiseDisjoint box := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨hpG, hpi, hpli, hri⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hpj, hplj, hrj⟩ := Finset.mem_filter.mp hq
    exact hne (hunique i hi j hj p hpG hpi hpli hri hpj hplj hrj)
  calc
    (∑ i ∈ pieces, (touchedKeysInSlab G (first i) (last i) (region i)).card) ≤
        ∑ i ∈ pieces, (box i).card := Finset.sum_le_sum fun i _ =>
      card_touchedKeysInSlab_le G (first i) (last i) (region i)
    _ = (pieces.biUnion box).card := (Finset.card_biUnion hdisj).symm
    _ ≤ G.card := Finset.card_le_card (by
      intro p hp
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hpi).1)

end DynamicallySuboptimal.Snapshot
