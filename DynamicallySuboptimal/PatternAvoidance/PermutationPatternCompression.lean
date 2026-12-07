import DynamicallySuboptimal.PatternAvoidance.PermutationPattern
import Mathlib.Data.Finset.Sort

namespace DynamicallySuboptimal.Geometry

/-- Applying order embeddings to both coordinates preserves and reflects
every strict permutation occurrence. No surjectivity of the embeddings is
required: membership in the image supplies the necessary preimages. -/
theorem containsPermutation_image_iff_of_orderEmbedding
    {α β γ δ : Type*} [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]
    [DecidableEq γ] [DecidableEq δ]
    {k : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (α × β))
    (f : α ↪o γ) (g : β ↪o δ) :
    ContainsPermutation p (S.image fun q => (f q.1, g q.2)) ↔
      ContainsPermutation p S := by
  classical
  constructor
  · rintro ⟨r, c, hr, hc, hmem⟩
    choose q hq hmap using fun i => Finset.mem_image.mp (hmem i)
    let r₀ : Fin k → β := fun i => (q i).2
    let c₀ : Fin k → α := fun j => (q (p.symm j)).1
    have hr₀ : ∀ i, g (r₀ i) = r i := by
      intro i
      exact congrArg Prod.snd (hmap i)
    have hc₀ : ∀ j, f (c₀ j) = c j := by
      intro j
      simpa [c₀] using congrArg Prod.fst (hmap (p.symm j))
    refine ⟨r₀, c₀, ?_, ?_, ?_⟩
    · intro i j hij
      apply g.lt_iff_lt.mp
      rw [hr₀, hr₀]
      exact hr hij
    · intro i j hij
      apply f.lt_iff_lt.mp
      rw [hc₀, hc₀]
      exact hc hij
    · intro i
      simpa [r₀, c₀] using hq i
  · exact containsPermutation_image f.strictMono g.strictMono

/-- A finite set with at most `m` distinct columns and at most `m` distinct
rows admits a cardinality-preserving compression into `Fin m × Fin m`.
The compression preserves and reflects every strict permutation pattern,
including the pattern of size zero. -/
theorem exists_fin_compression
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (m : ℕ)
    (hc : (S.image Prod.fst).card ≤ m)
    (hr : (S.image Prod.snd).card ≤ m) :
    ∃ T : Finset (Fin m × Fin m),
      T.card = S.card ∧
      ∀ (k : ℕ) (p : Equiv.Perm (Fin k)),
        ContainsPermutation p T ↔ ContainsPermutation p S := by
  classical
  let C := S.image Prod.fst
  let R := S.image Prod.snd
  let e : S ↪ (C × R) := {
    toFun := fun q =>
      (⟨q.val.1, Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩⟩,
       ⟨q.val.2, Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩⟩)
    inj' := by
      intro a b hab
      apply Subtype.ext
      exact Prod.ext (congrArg (fun q : C × R => q.1.val) hab)
        (congrArg (fun q : C × R => q.2.val) hab) }
  let U : Finset (C × R) := S.attach.map e
  have hforget : U.image (fun q => (q.1.val, q.2.val)) = S := by
    ext q
    constructor
    · intro hq
      obtain ⟨u, hu, huq⟩ := Finset.mem_image.mp hq
      obtain ⟨v, _, hvu⟩ := Finset.mem_map.mp hu
      have hvq : v.val = q := by
        rcases v with ⟨⟨a, b⟩, hv⟩
        exact (congrArg (fun w : C × R => (w.1.val, w.2.val)) hvu).trans huq
      exact hvq ▸ v.property
    · intro hq
      exact Finset.mem_image.mpr ⟨e ⟨q, hq⟩,
        Finset.mem_map.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  let f : C ↪o Fin m :=
    (C.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (Fin.castLEOrderEmb hc)
  let g : R ↪o Fin m :=
    (R.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (Fin.castLEOrderEmb hr)
  let T : Finset (Fin m × Fin m) := U.image (fun q => (f q.1, g q.2))
  have hinj : Function.Injective (fun q : C × R => (f q.1, g q.2)) := by
    intro a b hab
    exact Prod.ext (f.injective (congrArg Prod.fst hab))
      (g.injective (congrArg Prod.snd hab))
  refine ⟨T, ?_, ?_⟩
  · calc
      T.card = U.card := Finset.card_image_of_injective U hinj
      _ = S.card := by simp [U]
  · intro k p
    have hT : ContainsPermutation p T ↔ ContainsPermutation p U :=
      containsPermutation_image_iff_of_orderEmbedding p U f g
    have hS : ContainsPermutation p S ↔ ContainsPermutation p U := by
      rw [← hforget]
      exact containsPermutation_image_iff_of_orderEmbedding p U
        (OrderEmbedding.subtype fun x => x ∈ C)
        (OrderEmbedding.subtype fun y => y ∈ R)
    exact hT.trans hS.symm

end DynamicallySuboptimal.Geometry
