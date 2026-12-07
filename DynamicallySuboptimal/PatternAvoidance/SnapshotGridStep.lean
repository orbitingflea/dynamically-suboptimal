import DynamicallySuboptimal.PatternAvoidance.PermutationMatrixLinearBound
import DynamicallySuboptimal.PatternAvoidance.SnapshotShortRayMarkers
import DynamicallySuboptimal.PatternAvoidance.SnapshotBundleCounting

/-!
# The actual rightward grid step

The two source filters, short-ray marker estimates and interval charge
produce the coarser admissible subfamily and control its fine family.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

open DynamicallySuboptimal.Geometry

/-- A common coefficient for the marker and boundary errors. -/
def gridStepConstant (s : ℕ) : ℕ :=
  (1 + 2 * markerPieceConstant s) * (5 + 16 * (1 + permutationLinearConstant s)) +
    7 * markerPieceConstant s * permutationLinearConstant s +
    7 * markerPieceConstant s + 2 * (1 + permutationLinearConstant s)

private theorem combine_grid_step_bounds
    (C P : ℝ) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (e e' occ early late M N b d k L : ℝ)
    (hN : 0 ≤ N) (hE' : 0 ≤ e') (hb : 0 ≤ b) (hd : 0 ≤ d) (hk : 0 < k) (hbig : 1 ≤ k * k * L)
    (hsplit : e ≤ occ + early + late)
    (hocc : occ ≤ C * (3 * P * b + N / k + 2 * P * b * (k * k * L)))
    (hearly : early ≤ 2 * (1 + P) * b)
    (hlate : late ≤ M + 2 * C * (M + N / k + 2 * b * (k * k * L)))
    (hM : M ≤ k * e' + 4 * (N / k) + (16 * (1 + P)) * (b * d / k)) :
    e ≤ ((1 + 2 * C) * (5 + 16 * (1 + P)) + 7 * C * P + 7 * C + 2 * (1 + P)) *
      (k * e' + N / k + b * k ^ 2 * L + b * d / k) := by
  let A := 1 + 2 * C
  let U := k * e' + N / k + b * k ^ 2 * L + b * d / k
  have hk0 := hk.le
  have hterm1 : 0 ≤ k * e' := mul_nonneg hk0 hE'
  have hterm2 : 0 ≤ N / k := div_nonneg hN hk0
  have hterm3 : 0 ≤ b * k ^ 2 * L := by
    have := mul_nonneg hb (show 0 ≤ k * k * L by linarith)
    linarith only [show b * k ^ 2 * L = b * (k * k * L) by ring, this]
  have hterm4 : 0 ≤ b * d / k := div_nonneg (mul_nonneg hb hd) hk0
  have h1 : k * e' ≤ U := by dsimp [U]; linarith
  have h2 : N / k ≤ U := by dsimp [U]; linarith
  have h3 : b * k ^ 2 * L ≤ U := by dsimp [U]; linarith
  have h4 : b * d / k ≤ U := by dsimp [U]; linarith
  have hbu : b ≤ U := (show b ≤ b * k ^ 2 * L by
    nlinarith only [mul_le_mul_of_nonneg_left hbig hb]).trans h3
  have hm : M ≤ (5 + 16 * (1 + P)) * U := by
    have hboundary : 0 ≤ 16 * (1 + P) := by positivity
    calc
      M ≤ _ := hM
      _ ≤ U + 4 * U + (16 * (1 + P)) * U := add_le_add
        (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num)))
        (mul_le_mul_of_nonneg_left h4 hboundary)
      _ = _ := by ring
  have hAo : occ ≤ (5 * C * P + C) * U := by
    have hCP : 0 ≤ 2 * P := by positivity
    have hCP' : 0 ≤ 3 * P := by positivity
    calc
      occ ≤ _ := hocc
      _ = C * ((3 * P) * b + N / k + (2 * P) * (b * k ^ 2 * L)) := by ring
      _ ≤ C * ((3 * P) * U + U + (2 * P) * U) := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hbu hCP') h2)
          (mul_le_mul_of_nonneg_left h3 hCP)) hC
      _ = _ := by ring
  have hl : late ≤ (A * (5 + 16 * (1 + P)) + 6 * C) * U := by
    calc
      late ≤ _ := hlate
      _ = A * M + (2 * C) * (N / k) + (4 * C) * (b * k ^ 2 * L) := by dsimp [A]; ring
      _ ≤ A * ((5 + 16 * (1 + P)) * U) + (2 * C) * U + (4 * C) * U :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm (by dsimp [A]; positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity)))
          (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = _ := by ring
  have hu : 0 ≤ U := le_trans hb hbu
  calc
    e ≤ _ := hsplit
    _ ≤ (5 * C * P + C) * U + (2 * (1 + P)) * U +
        (A * (5 + 16 * (1 + P)) + 6 * C) * U :=
      add_le_add (add_le_add hAo (hearly.trans
        (mul_le_mul_of_nonneg_left hbu (by positivity)))) hl
    _ = (A * (5 + 16 * (1 + P)) + 5 * C * P + 7 * C + 2 * (1 + P)) * U := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [A]; nlinarith only [mul_nonneg hC hP]) hu

/-- A rightward family admits a parent subfamily obeying the multiscale grid-step bound. -/
theorem exists_rightward_grid_step {n s : ℕ}
    {X : List (Fin n)} {S : RepresentativeSnapshot X} (hlen : X.length = n) (π : Equiv.Perm (Fin s))
    (hs : 2 ≤ s) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (hfactor : d ≤ Multiscale.bandCount X.length D)
    {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D false E) :
    ∃ E' ⊆ E, S.IsCoarseRepresentativeFamily (D * d) false E' ∧
      (E.card : ℝ) ≤ (gridStepConstant s : ℝ) *
        ((k : ℝ) * E'.card + (S.grid.card : ℝ) / k +
          (Multiscale.bandCount X.length D : ℝ) * (k : ℝ) ^ 2 *
            Multiscale.logFactor (s * 7 - 1) d +
          (Multiscale.bandCount X.length D : ℝ) * d / k) := by
  classical
  let : NeZero s := ⟨by omega⟩
  have hd0 : 0 < d := by omega
  have hk0 : 0 < k := by omega
  let L := lateEmptyParentRepresentatives S D d E
  have hLsub : L ⊆ E := Finset.filter_subset _ _
  have hL := hE.mono hLsub
  obtain ⟨F, hFL, hFcard, _, hFinj⟩ :=
    exists_thin_childVertexParentKey (S := S) (D := D) (d := d) L
  have hF := hL.mono hFL
  have hFempty : ∀ p ∈ F,
      (uniformKeyBand (D * d) p.1, S.sourceBand (D * d) p) ∉
        uniformOccupied X (D * d) := fun _ hp => (Finset.mem_filter.mp (hFL hp)).2.1
  have hFafter : ∀ p ∈ F, S.sourceBand (D * d) p < uniformTimeBand (D * d) p.2 :=
    fun _ hp => (Finset.mem_filter.mp (hFL hp)).2.2
  obtain ⟨E', hE'F, hE', hpair⟩ := exists_coarseParentFamily_card_bound hF hd0 hFempty hFafter
    (fun _ hp _ hq hv hb => hFinj hp hq (Prod.ext hv hb)) k hk
  refine ⟨E', hE'F.trans (hFL.trans hLsub), hE', ?_⟩
  let B := Multiscale.bandCount X.length D
  let P := permutationLinearConstant s
  let C := markerPieceConstant s
  let N := S.grid.card
  let M := (L.image (S.childVertexParentKey D d)).card
  let J := Multiscale.logFactor (s * 7 - 1) d
  have hV := card_image_sourceVertex_le hF (Nat.mul_pos hE.width_pos hd0)
  have hO := card_uniformOccupied_le hlen hs (Nat.mul_pos hE.width_pos hd0) havoid
  have hB := mul_parent_bandCount_le_twice_child hE.width_pos hd0 hfactor
  have hboundary : 2 * ((F.image (S.sourceVertex (D * d))).card * (d * d)) ≤
      4 * (1 + P) * B * d := by
    calc
      _ ≤ 2 * ((Multiscale.bandCount X.length (D * d) +
          P * Multiscale.bandCount X.length (D * d)) * (d * d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hV.trans (Nat.add_le_add_left hO _)))
      _ = 2 * (1 + P) * (d * Multiscale.bandCount X.length (D * d)) * d := by ring
      _ ≤ 2 * (1 + P) * (2 * B) * d := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hB)
      _ = _ := by ring
  have hpairN : k * M ≤ k * k * E'.card + 4 * (N + 4 * (1 + P) * B * d) := by
    change F.card = M at hFcard
    rw [← hFcard]
    exact hpair.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left hboundary _)) _)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hM : (M : ℝ) ≤ k * E'.card + 4 * ((N : ℝ) / k) +
      (16 * (1 + (P : ℝ))) * ((B : ℝ) * d / k) := by
    have hreal : (k : ℝ) * (M : ℝ) ≤ (k : ℝ) * k * E'.card +
        4 * ((N : ℝ) + 4 * (1 + (P : ℝ)) * (B : ℝ) * d) := by
      exact_mod_cast hpairN
    apply (le_of_mul_le_mul_right ?_ hkR)
    calc
      (M : ℝ) * k ≤ (k : ℝ) * k * E'.card +
          4 * ((N : ℝ) + 4 * (1 + (P : ℝ)) * (B : ℝ) * d) := by
        simpa only [mul_comm (M : ℝ) (k : ℝ)] using hreal
      _ = _ := by field_simp; ring
  have hsplit := card_le_occupied_add_early_add_late (D := D) (d := d) hE
  have hocc := card_occupiedParentSourceRepresentatives_le hlen π hs havoid hd0 hk0 hfactor hE
  have hearly := card_earlyEmptyParentRepresentatives_le hlen π hs havoid hd0 hfactor hE
  have hlate := card_representatives_le_pair_count hlen π havoid hd0 hk0 hfactor hL
  have hdiv : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := by
    apply (le_div_iff₀ hkR).mpr
    exact_mod_cast Nat.div_mul_le_self N k
  have hoccR : ((occupiedParentSourceRepresentatives S D d E).card : ℝ) ≤
      C * (3 * P * B + (N : ℝ) / k + 2 * P * B * (k * k * J)) := by
    apply le_trans (b := (C : ℝ) * (3 * P * B + ((N / k : ℕ) : ℝ) +
      2 * P * B * (k * k * J)))
    · exact_mod_cast hocc
    · gcongr
  have hlateR : (L.card : ℝ) ≤ (M : ℝ) + 2 * C *
      (M + (N : ℝ) / k + 2 * B * (k * k * J)) := by
    apply le_trans (b := (M : ℝ) + 2 * C * (M + ((N / k : ℕ) : ℝ) + 2 * B * (k * k * J)))
    · exact_mod_cast hlate
    · gcongr
  have hJ : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have hbig : (1 : ℝ) ≤ (k : ℝ) * k * J := by
    have hk1 : 1 ≤ k := by omega
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul hk1 hk1) hJ
    exact_mod_cast hmul
  simpa only [gridStepConstant, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    combine_grid_step_bounds (C : ℝ) (P : ℝ) (by positivity) (by positivity)
      (E.card : ℝ) (E'.card : ℝ) ((occupiedParentSourceRepresentatives S D d E).card : ℝ)
      ((earlyEmptyParentRepresentatives S D d E).card : ℝ) (L.card : ℝ) (M : ℝ) (N : ℝ)
      (B : ℝ) (d : ℝ) (k : ℝ) (J : ℝ) (by positivity) (by positivity) (by positivity)
      (by positivity) hkR hbig (by exact_mod_cast hsplit) hoccR
      (by exact_mod_cast hearly) hlateR hM

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
