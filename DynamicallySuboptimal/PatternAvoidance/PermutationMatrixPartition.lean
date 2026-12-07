import DynamicallySuboptimal.PatternAvoidance.PermutationMatrixBlocks
import Mathlib.Tactic.Ring

/-!
# The permutation-matrix block recurrence

An `N*s` square grid is partitioned into `N*N` cells of side `s`.
The contraction preserves permutation avoidance; wide and tall cells have
bounded multiplicity, while every other cell has at most `(k-1)^2` points.
-/

namespace DynamicallySuboptimal.Geometry

open scoped BigOperators

def matrixBlockCoords {N s : ℕ} (q : Fin (N * s) × Fin (N * s)) : Fin N × Fin N :=
  (q.1.divNat, q.2.divNat)

def matrixBlockCell {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s)))
    (b : Fin N × Fin N) : Finset (Fin (N * s) × Fin (N * s)) :=
  S.filter (fun q => matrixBlockCoords q = b)

def matrixBlockCols {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s)))
    (b : Fin N × Fin N) : Finset (Fin s) :=
  (matrixBlockCell S b).image (fun q => q.1.modNat)

def matrixBlockRows {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s)))
    (b : Fin N × Fin N) : Finset (Fin s) :=
  (matrixBlockCell S b).image (fun q => q.2.modNat)

def matrixBlockContract {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s))) :
    Finset (Fin N × Fin N) := S.image matrixBlockCoords

def matrixWideBlocks {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s)))
    (k : ℕ) : Finset (Fin N × Fin N) :=
  (matrixBlockContract S).filter (fun b => k ≤ (matrixBlockCols S b).card)

def matrixTallBlocks {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s)))
    (k : ℕ) : Finset (Fin N × Fin N) :=
  (matrixBlockContract S).filter (fun b => k ≤ (matrixBlockRows S b).card)

def matrixBlockEmbedding {N s : ℕ} (b : Fin N) : Fin s ↪o Fin (N * s) :=
  OrderEmbedding.ofStrictMono (fun j => finProdFinEquiv (b, j)) (by
    intro i j hij
    change i.val + s * b.val < j.val + s * b.val
    exact Nat.add_lt_add_right hij _)

theorem matrixBlock_divNat_monotone {N s : ℕ} :
    Monotone (fun q : Fin (N * s) => q.divNat) := by
  intro q r hqr
  change q.val / s ≤ r.val / s
  exact Nat.div_le_div_right hqr

theorem avoidsPermutation_matrixBlockContract {k N s : ℕ}
    (p : Equiv.Perm (Fin k)) (S : Finset (Fin (N * s) × Fin (N * s)))
    (havoid : AvoidsPermutation p S) : AvoidsPermutation p (matrixBlockContract S) := by
  exact avoidsPermutation_image_monotone matrixBlock_divNat_monotone
    matrixBlock_divNat_monotone havoid

theorem matrixBlockCell_card_le_cols_mul_rows {N s : ℕ}
    (S : Finset (Fin (N * s) × Fin (N * s))) (b : Fin N × Fin N) :
    (matrixBlockCell S b).card ≤ (matrixBlockCols S b).card * (matrixBlockRows S b).card := by
  let residues := fun q : Fin (N * s) × Fin (N * s) => (q.1.modNat, q.2.modNat)
  have hinj : Set.InjOn residues (matrixBlockCell S b : Set _) := by
    intro q hq r hr heq
    have hcoords : matrixBlockCoords q = matrixBlockCoords r :=
      (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr).2.symm
    have hdivc : q.1.divNat = r.1.divNat := congrArg Prod.fst hcoords
    have hdivr : q.2.divNat = r.2.divNat := congrArg Prod.snd hcoords
    have hmodc : q.1.modNat = r.1.modNat := congrArg Prod.fst heq
    have hmodr : q.2.modNat = r.2.modNat := congrArg Prod.snd heq
    apply Prod.ext
    · apply finProdFinEquiv.symm.injective
      change (q.1.divNat, q.1.modNat) = (r.1.divNat, r.1.modNat)
      exact Prod.ext hdivc hmodc
    · apply finProdFinEquiv.symm.injective
      change (q.2.divNat, q.2.modNat) = (r.2.divNat, r.2.modNat)
      exact Prod.ext hdivr hmodr
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_product]
  apply Finset.card_le_card
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
  exact Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨q, hq, rfl⟩, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩

theorem matrixBlockCols_card_le_side {N s : ℕ}
    (S : Finset (Fin (N * s) × Fin (N * s))) (b : Fin N × Fin N) :
    (matrixBlockCols S b).card ≤ s := by
  exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)

theorem matrixBlockRows_card_le_side {N s : ℕ}
    (S : Finset (Fin (N * s) × Fin (N * s))) (b : Fin N × Fin N) :
    (matrixBlockRows S b).card ≤ s := by
  exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)

theorem matrixBlockCell_card_le_side_sq {N s : ℕ}
    (S : Finset (Fin (N * s) × Fin (N * s))) (b : Fin N × Fin N) :
    (matrixBlockCell S b).card ≤ s * s :=
  (matrixBlockCell_card_le_cols_mul_rows S b).trans
    (Nat.mul_le_mul (matrixBlockCols_card_le_side S b) (matrixBlockRows_card_le_side S b))

theorem matrixBlockCell_card_le_sub_one_sq_of_not_wide_tall {N s k : ℕ}
    (S : Finset (Fin (N * s) × Fin (N * s))) {b : Fin N × Fin N}
    (hb : b ∈ matrixBlockContract S) (hwide : b ∉ matrixWideBlocks S k)
    (htall : b ∉ matrixTallBlocks S k) :
    (matrixBlockCell S b).card ≤ (k - 1) * (k - 1) := by
  have hc : (matrixBlockCols S b).card < k := by
    by_contra h
    exact hwide (Finset.mem_filter.mpr ⟨hb, le_of_not_gt h⟩)
  have hr : (matrixBlockRows S b).card < k := by
    by_contra h
    exact htall (Finset.mem_filter.mpr ⟨hb, le_of_not_gt h⟩)
  exact (matrixBlockCell_card_le_cols_mul_rows S b).trans
    (Nat.mul_le_mul (by omega : (matrixBlockCols S b).card ≤ k - 1)
      (by omega : (matrixBlockRows S b).card ≤ k - 1))

private theorem block_source_eq_embedding {N s : ℕ} {q : Fin (N * s)}
    {b : Fin N} {j : Fin s} (hdiv : q.divNat = b) (hmod : q.modNat = j) :
    q = matrixBlockEmbedding b j := by
  apply finProdFinEquiv.symm.injective
  change (q.divNat, q.modNat) = finProdFinEquiv.symm (finProdFinEquiv (b, j))
  rw [finProdFinEquiv.symm_apply_apply]
  exact Prod.ext hdiv hmod

private theorem card_filter_fst_eq_card_row_filter {N : ℕ} (B : Finset (Fin N × Fin N))
    (c : Fin N) :
    (B.filter (fun b => b.1 = c)).card =
      (Finset.univ.filter (fun r : Fin N => (c, r) ∈ B)).card := by
  apply Finset.card_bij (fun b _ => b.2)
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbB, hbc⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [← hbc] using hbB⟩
  · intro b hb d hd heq
    exact Prod.ext ((Finset.mem_filter.mp hb).2.trans (Finset.mem_filter.mp hd).2.symm) heq
  · intro r hr
    exact ⟨(c, r), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, rfl⟩, rfl⟩

theorem matrixWideBlocks_card_le {k N s : ℕ}
    (p : Equiv.Perm (Fin k)) (S : Finset (Fin (N * s) × Fin (N * s)))
    (havoid : AvoidsPermutation p S) :
    (matrixWideBlocks S k).card ≤ (k - 1) * Nat.choose s k * N := by
  have hcard := Finset.card_le_mul_card_image_of_maps_to
    (f := Prod.fst) (s := matrixWideBlocks S k) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) ((k - 1) * Nat.choose s k) ?_
  · simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  intro c _
  rw [card_filter_fst_eq_card_row_filter]
  apply card_wide_rowGroups_le_sub_one_mul_choose p S havoid
    (fun q => q.divNat) matrixBlock_divNat_monotone (matrixBlockEmbedding c)
    (fun r => matrixBlockCols S (c, r))
  · intro r hr
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2).2
  · intro r hr j hj
    rcases Finset.mem_image.mp hj with ⟨q, hq, hqmod⟩
    rcases Finset.mem_filter.mp hq with ⟨hqS, hqcoords⟩
    have hqcol : q.1.divNat = c := congrArg Prod.fst hqcoords
    have hqrow : q.2.divNat = r := congrArg Prod.snd hqcoords
    exact ⟨q.2, hqrow, by rwa [← block_source_eq_embedding hqcol hqmod]⟩

theorem matrixTallBlocks_card_le {k N s : ℕ}
    (p : Equiv.Perm (Fin k)) (S : Finset (Fin (N * s) × Fin (N * s)))
    (havoid : AvoidsPermutation p S) :
    (matrixTallBlocks S k).card ≤ (k - 1) * Nat.choose s k * N := by
  have hcard := Finset.card_le_mul_card_image_of_maps_to
    (f := Prod.snd) (s := matrixTallBlocks S k) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) ((k - 1) * Nat.choose s k) ?_
  · simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  intro r _
  have hswapcard : ((matrixTallBlocks S k).filter (fun b => b.2 = r)).card =
      (Finset.univ.filter (fun c : Fin N => (c, r) ∈ matrixTallBlocks S k)).card := by
    apply Finset.card_bij (fun b _ => b.1)
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbB, hbr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [← hbr] using hbB⟩
    · intro b hb d hd heq
      exact Prod.ext heq ((Finset.mem_filter.mp hb).2.trans (Finset.mem_filter.mp hd).2.symm)
    · intro c hc
      exact ⟨(c, r), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2, rfl⟩, rfl⟩
  rw [hswapcard]
  apply card_tall_colGroups_le_sub_one_mul_choose p S havoid
    (fun q => q.divNat) matrixBlock_divNat_monotone (matrixBlockEmbedding r)
    (fun c => matrixBlockRows S (c, r))
  · intro c hc
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc).2).2
  · intro c hc j hj
    rcases Finset.mem_image.mp hj with ⟨q, hq, hqmod⟩
    rcases Finset.mem_filter.mp hq with ⟨hqS, hqcoords⟩
    have hqcol : q.1.divNat = c := congrArg Prod.fst hqcoords
    have hqrow : q.2.divNat = r := congrArg Prod.snd hqcoords
    exact ⟨q.1, hqcol, by rwa [← block_source_eq_embedding hqrow hqmod]⟩

private theorem sum_le_card_mul_add_of_two_exception_sets {ι : Type*} [DecidableEq ι]
    (D W T : Finset ι) (f : ι → ℕ) (q M : ℕ)
    (hW : W ⊆ D) (hT : T ⊆ D)
    (hlarge : ∀ b ∈ D, f b ≤ M)
    (hsmall : ∀ b ∈ D, b ∉ W → b ∉ T → f b ≤ q) :
    ∑ b ∈ D, f b ≤ q * D.card + M * W.card + M * T.card := by
  have hpoint : ∀ b ∈ D,
      f b ≤ q + (if b ∈ W then M else 0) + (if b ∈ T then M else 0) := by
    intro b hb
    by_cases hbW : b ∈ W
    · have hle := hlarge b hb
      simp only [hbW, ite_true]
      omega
    · by_cases hbT : b ∈ T
      · have hle := hlarge b hb
        simp only [hbW, hbT, ite_false, ite_true]
        omega
      · simpa [hbW, hbT] using hsmall b hb hbW hbT
  have hsumW : (∑ b ∈ D, if b ∈ W then M else 0) = M * W.card := by
    rw [← Finset.sum_filter]
    have hfilter : D.filter (fun b => b ∈ W) = W := by
      ext b
      exact ⟨fun hb => (Finset.mem_filter.mp hb).2,
        fun hb => Finset.mem_filter.mpr ⟨hW hb, hb⟩⟩
    rw [hfilter]
    simp [Nat.mul_comm]
  have hsumT : (∑ b ∈ D, if b ∈ T then M else 0) = M * T.card := by
    rw [← Finset.sum_filter]
    have hfilter : D.filter (fun b => b ∈ T) = T := by
      ext b
      exact ⟨fun hb => (Finset.mem_filter.mp hb).2,
        fun hb => Finset.mem_filter.mpr ⟨hT hb, hb⟩⟩
    rw [hfilter]
    simp [Nat.mul_comm]
  calc
    (∑ b ∈ D, f b) ≤ ∑ b ∈ D,
        (q + (if b ∈ W then M else 0) + (if b ∈ T then M else 0)) :=
      Finset.sum_le_sum hpoint
    _ = q * D.card + M * W.card + M * T.card := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumW, hsumT]
      simp [Nat.mul_comm]

/-- One step of the permutation-matrix block recurrence. Wide and tall
cells are paid at full capacity; all remaining cells have at most `(k-1)^2`
points. This holds for every block side and number of blocks, including zero. -/
theorem card_le_block_recurrence_of_avoidsPermutation {k N s : ℕ}
    (p : Equiv.Perm (Fin k)) (S : Finset (Fin (N * s) × Fin (N * s)))
    (havoid : AvoidsPermutation p S) :
    S.card ≤ (k - 1) ^ 2 * (matrixBlockContract S).card +
      2 * s ^ 2 * (k - 1) * Nat.choose s k * N := by
  have hsum : S.card = ∑ b ∈ matrixBlockContract S, (matrixBlockCell S b).card :=
    Finset.card_eq_sum_card_image matrixBlockCoords S
  have hcount := sum_le_card_mul_add_of_two_exception_sets
    (matrixBlockContract S) (matrixWideBlocks S k) (matrixTallBlocks S k)
    (fun b => (matrixBlockCell S b).card) ((k - 1) * (k - 1)) (s * s)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun b _ => matrixBlockCell_card_le_side_sq S b)
    (fun _ hb hwide htall =>
      matrixBlockCell_card_le_sub_one_sq_of_not_wide_tall S hb hwide htall)
  rw [← hsum] at hcount
  have hwide := matrixWideBlocks_card_le p S havoid
  have htall := matrixTallBlocks_card_le p S havoid
  calc
    S.card ≤ (k - 1) * (k - 1) * (matrixBlockContract S).card +
        (s * s) * (matrixWideBlocks S k).card + (s * s) * (matrixTallBlocks S k).card :=
      hcount
    _ ≤ (k - 1) * (k - 1) * (matrixBlockContract S).card +
        (s * s) * ((k - 1) * Nat.choose s k * N) +
        (s * s) * ((k - 1) * Nat.choose s k * N) :=
      Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left (s * s) hwide) _)
        (Nat.mul_le_mul_left (s * s) htall)
    _ = (k - 1) ^ 2 * (matrixBlockContract S).card +
        2 * s ^ 2 * (k - 1) * Nat.choose s k * N := by ring

end DynamicallySuboptimal.Geometry
