import DynamicallySuboptimal.PatternAvoidance.UniformGridBands
import DynamicallySuboptimal.PatternAvoidance.MultiscaleSchedule
import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting on uniform child and parent grids

Band-occupancy counts on uniform child and parent grids for representative snapshots.
-/

namespace DynamicallySuboptimal.Snapshot

private def divideCell (d : ℕ) (Q : ℕ × ℕ) : ℕ × ℕ :=
  (Q.1 / d, Q.2 / d)

private theorem mem_childBandRange {d u H : ℕ} (hd : 0 < d) :
    u ∈ Finset.Ico (H * d) ((H + 1) * d) ↔ u / d = H := by
  rw [Finset.mem_Ico, Nat.div_eq_iff hd, Nat.add_mul]
  omega

private theorem card_childBandRange (H d : ℕ) :
    (Finset.Ico (H * d) ((H + 1) * d)).card = d := by
  rw [Nat.card_Ico, Nat.add_mul]
  omega

private theorem gapIndex_bounds_in_childBandRange (O : Finset (ℕ × ℕ))
    {d j K u : ℕ} (hd : 0 < d) (hj : j / d = K) :
    gapIndex O u (K * d) ≤ gapIndex O u j ∧
      gapIndex O u j ≤ gapIndex O u (K * d) +
        (O.filter fun q => q.2 = u ∧ q.1 / d = K).card := by
  obtain ⟨hstart, hend⟩ := Finset.mem_Ico.mp (mem_childBandRange hd |>.mpr hj)
  refine ⟨gapIndex_mono O u hstart, ?_⟩
  rw [gapIndex_eq_card_filter, gapIndex_eq_card_filter]
  let A := O.filter fun q => q.2 = u ∧ q.1 < K * d
  let B := O.filter fun q => q.2 = u ∧ q.1 / d = K
  apply (Finset.card_le_card (t := A ∪ B) ?_).trans (Finset.card_union_le A B)
  intro q hq
  obtain ⟨hqO, hqu, hqj⟩ := Finset.mem_filter.mp hq
  by_cases hqstart : q.1 < K * d
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqO, hqu, hqstart⟩)
  · have hqrange : q.1 ∈ Finset.Ico (K * d) ((K + 1) * d) :=
      Finset.mem_Ico.mpr ⟨le_of_not_gt hqstart, hqj.trans hend⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hqO, hqu, (mem_childBandRange hd).mp hqrange⟩)

/-- Inside one parent cell, each child time band contributes at most
one gap plus one per occupied child cell. The child bands may label any
finite family of points. -/
theorem card_child_vertices_in_parent_cell_le_of_child_bands {α : Type*}
    (O : Finset (ℕ × ℕ)) (E : Finset α) (key time : α → ℕ) (Q : ℕ × ℕ)
    {d : ℕ} (hd : 0 < d) :
    (((E.filter fun p => (key p / d, time p / d) = Q).image
          fun p => (time p, gapIndex O (time p) (key p))).card) ≤
      d + (O.filter fun q => (q.1 / d, q.2 / d) = Q).card := by
  let S := E.filter fun p => (key p / d, time p / d) = Q
  let V := S.image fun p => (time p, gapIndex O (time p) (key p))
  let U := Finset.Ico (Q.2 * d) ((Q.2 + 1) * d)
  have hband : ∀ p ∈ S, (key p / d, time p / d) = Q :=
    fun _ hp => (Finset.mem_filter.mp hp).2
  have hU : (↑V : Set (ℕ × ℕ)).MapsTo Prod.fst ↑U := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact (mem_childBandRange hd).mpr (congrArg Prod.snd (hband p hp))
  have hrow : ∀ u, (V.filter fun v => v.1 = u).card ≤
      1 + (O.filter fun q => q.2 = u ∧ q.1 / d = Q.1).card := by
    intro u
    let L := gapIndex O u (Q.1 * d)
    let C := (O.filter fun q => q.2 = u ∧ q.1 / d = Q.1).card
    have hc := Finset.card_le_card_of_injOn Prod.snd
      (s := V.filter fun v => v.1 = u) (t := Finset.Icc L (L + C)) (by
        intro v hv
        obtain ⟨hv, hrow⟩ := Finset.mem_filter.mp hv
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
        have h := gapIndex_bounds_in_childBandRange O hd (congrArg Prod.fst (hband p hp))
          (u := u)
        change time p = u at hrow
        change _ ∈ Finset.Icc L (L + C)
        rw [Finset.mem_Icc]
        simpa only [hrow] using h) (by
        intro v hv w hw heq
        exact Prod.ext ((Finset.mem_filter.mp hv).2.trans
          (Finset.mem_filter.mp hw).2.symm) heq)
    rw [Nat.card_Icc] at hc
    change _ ≤ 1 + C
    omega
  have hrowOccupied (u : ℕ) (hu : u ∈ U) :
      (O.filter fun q => q.2 = u ∧ q.1 / d = Q.1) =
        ((O.filter fun q => divideCell d q = Q).filter fun q => q.2 = u) := by
    ext q
    simp only [Finset.mem_filter, divideCell, Prod.ext_iff]
    have huq := (mem_childBandRange hd).mp hu
    constructor
    · rintro ⟨hq, hqu, hqcol⟩
      exact ⟨⟨hq, hqcol, by rwa [hqu]⟩, hqu⟩
    · rintro ⟨⟨hq, hqcol, _⟩, hqu⟩
      exact ⟨hq, hqu, hqcol⟩
  have hO : (↑(O.filter fun q => divideCell d q = Q) : Set (ℕ × ℕ)).MapsTo Prod.snd ↑U := by
    intro q hq
    exact (mem_childBandRange hd).mpr (congrArg Prod.snd (Finset.mem_filter.mp hq).2)
  calc
    V.card = ∑ u ∈ U, (V.filter fun v => v.1 = u).card :=
      Finset.card_eq_sum_card_fiberwise hU
    _ ≤ ∑ u ∈ U, (1 + (O.filter fun q => q.2 = u ∧ q.1 / d = Q.1).card) :=
      Finset.sum_le_sum fun u _ => hrow u
    _ = d + (O.filter fun q => divideCell d q = Q).card := by
      rw [Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
        exact card_childBandRange Q.2 d
      · rw [Finset.card_eq_sum_card_fiberwise hO]
        exact Finset.sum_congr rfl fun u hu => congrArg Finset.card (hrowOccupied u hu)

/-- Summing the counts across occupied parent cells charges every
occupied child cell once. The source labels need not come from a run. -/
theorem sum_card_child_vertices_in_occupied_parent_cells_le_of_child_bands {α : Type*}
    (O : Finset (ℕ × ℕ)) (E : Finset α) (key time : α → ℕ)
    {d : ℕ} (hd : 0 < d) :
    (∑ Q ∈ O.image (fun q => (q.1 / d, q.2 / d)),
      ((E.filter fun p => (key p / d, time p / d) = Q).image
        fun p => (time p, gapIndex O (time p) (key p))).card) ≤
      d * (O.image fun q => (q.1 / d, q.2 / d)).card + O.card := by
  let P := O.image (divideCell d)
  calc
    _ ≤ ∑ Q ∈ P, (d + (O.filter fun q => divideCell d q = Q).card) :=
      Finset.sum_le_sum fun Q _ =>
        card_child_vertices_in_parent_cell_le_of_child_bands O E key time Q hd
    _ = _ := by
      rw [Finset.sum_add_distrib]
      have hmap : (↑O : Set (ℕ × ℕ)).MapsTo (divideCell d) ↑P :=
        fun _ hq => Finset.mem_image_of_mem _ hq
      rw [← Finset.card_eq_sum_card_fiberwise hmap]
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm P.card d]
      rfl

/-- Available (time band, gap index) pairs. A row with `a` occupied
cells has at most `a+1` gap indices, some possibly unattained. -/
def uniformGapSlots (O : Finset (ℕ × ℕ)) (b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range b).biUnion fun u =>
    (Finset.range ((occupiedColumns O u).card + 1)).image fun g => (u, g)

private theorem card_occupiedColumns_eq {O : Finset (ℕ × ℕ)} (u : ℕ) :
    (occupiedColumns O u).card = (O.filter fun q => q.2 = u).card := by
  unfold occupiedColumns
  apply Finset.card_image_of_injOn
  intro p hp q hq heq
  exact Prod.ext heq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)

/-- The number of available gap slots is at most one per time band
plus one per occupied cell. -/
theorem card_uniformGapSlots_le (O : Finset (ℕ × ℕ)) (b : ℕ) :
    (uniformGapSlots O b).card ≤ b + O.card := by
  calc
    _ ≤ ∑ u ∈ Finset.range b,
        ((Finset.range ((occupiedColumns O u).card + 1)).image fun g => (u, g)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ u ∈ Finset.range b, ((occupiedColumns O u).card + 1) :=
      Finset.sum_le_sum fun u _ => (Finset.card_image_le).trans_eq (Finset.card_range _)
    _ = (O.filter fun q => q.2 ∈ Finset.range b).card + b := by
      simp only [card_occupiedColumns_eq, Finset.sum_add_distrib, Finset.sum_const,
        Nat.smul_one_eq_cast, Finset.card_range]
      rw [Finset.sum_card_fiberwise_eq_card_filter O (Finset.range b) Prod.snd]
      rfl
    _ ≤ b + O.card := by
      rw [Nat.add_comm b O.card]
      exact Nat.add_le_add_right (Finset.card_filter_le _ _) _

private theorem bandCount_le_iff {m W j : ℕ} (hW : 0 < W) :
    Multiscale.bandCount m W ≤ j ↔ m ≤ W * j := by
  calc
    _ ↔ (m + W - 1) / W < j + 1 := Nat.lt_succ_iff.symm
    _ ↔ m + W - 1 < (j + 1) * W := Nat.div_lt_iff_lt_mul hW
    _ ↔ _ := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j W]; omega

/-- The child band count covers the parent count after rounding up to
a multiple of `d`. This is at most twice the child count for an
admissible contraction factor. -/
theorem mul_parent_bandCount_le_twice_child {m D d : ℕ} (hD : 0 < D)
    (hd : 0 < d) (hfactor : d ≤ Multiscale.bandCount m D) :
    d * Multiscale.bandCount m (D * d) ≤ 2 * Multiscale.bandCount m D := by
  let B := Multiscale.bandCount m D
  have hparent : Multiscale.bandCount m (D * d) ≤ Multiscale.bandCount B d := by
    apply (bandCount_le_iff (Nat.mul_pos hD hd)).mpr
    rw [Nat.mul_assoc]
    exact (Multiscale.bandCount_covers m D hD).trans
      (Nat.mul_le_mul_left D (Multiscale.bandCount_covers B d hd))
  have hb : d * Multiscale.bandCount B d ≤ B + d - 1 := by
    unfold Multiscale.bandCount
    exact Nat.mul_div_le _ _
  exact (Nat.mul_le_mul_left d hparent).trans (hb.trans (by dsimp [B] at *; omega))

/-- Representatives with targets in one chosen parent key band. -/
def representativesInKeyBand {n : ℕ} (W : ℕ) (E : Finset (Point n))
    (K : ℕ) : Finset (Point n) :=
  E.filter fun p => uniformKeyBand W p.1 = K

/-- All parent key bands of a permutation lie within the grid's rounded
parent band count. -/
theorem card_image_parent_keyBand_le {n D d : ℕ} {X : List (Fin n)}
    (hlen : X.length = n) (hD : 0 < D) (hd : 0 < d) (E : Finset (Point n)) :
    (E.image (fun p => uniformKeyBand (D * d) p.1)).card ≤
      Multiscale.bandCount X.length (D * d) := by
  rw [← Finset.card_range (Multiscale.bandCount X.length (D * d))]
  apply Finset.card_le_card
  intro K hK
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hK
  apply Finset.mem_range.mpr
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hD hd)).mpr
  have hkey : p.1.val < X.length := by rw [hlen]; exact p.1.isLt
  apply lt_of_lt_of_le hkey
  simpa only [Nat.mul_comm (D * d)] using
    Multiscale.bandCount_covers X.length (D * d) (Nat.mul_pos hD hd)

/-- Counting `d` matrix columns for each parent target band costs at
most twice the child grid width. -/
theorem mul_card_image_parent_keyBand_le {n D d : ℕ} {X : List (Fin n)}
    (hlen : X.length = n) (hD : 0 < D) (hd : 0 < d)
    (hfactor : d ≤ Multiscale.bandCount X.length D) (E : Finset (Point n)) :
    d * (E.image (fun p => uniformKeyBand (D * d) p.1)).card ≤
      2 * Multiscale.bandCount X.length D :=
  (Nat.mul_le_mul_left d (card_image_parent_keyBand_le hlen hD hd E)).trans
    (mul_parent_bandCount_le_twice_child hD hd hfactor)

end DynamicallySuboptimal.Snapshot
