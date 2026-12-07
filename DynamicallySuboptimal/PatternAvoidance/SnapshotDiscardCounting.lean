import DynamicallySuboptimal.PatternAvoidance.PermutationMatrixLinearBound
import DynamicallySuboptimal.PatternAvoidance.UniformGridCounting
import DynamicallySuboptimal.PatternAvoidance.SnapshotIntervalBundling

/-!
# Discard counts for a representative snapshot

Uses source contacts and snapshot row bounds to bound discarded representatives
by coarse-grid occupancy.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

open DynamicallySuboptimal.Geometry

/-- The source cell of a representative in the snapshot. -/
def sourceCell {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) (p : Point n) : ℕ × ℕ := (uniformKeyBand D p.1, S.sourceBand D p)

/-- All representatives in one source cell. -/
def representativesInSourceCell {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D : ℕ) (E : Finset (Point n)) (Q : ℕ × ℕ) : Finset (Point n) :=
  E.filter fun p => S.sourceCell D p = Q

/-- The child vertices associated to occupied parent cells are bounded
by one gap per child time band plus the occupied child cells. -/
theorem sum_card_child_vertices_in_occupied_parent_cells_le {n D d : ℕ}
    {X : List (Fin n)} {S : RepresentativeSnapshot X} (E : Finset (Point n)) (hd : 0 < d) :
    (∑ Q ∈ uniformOccupied X (D * d),
      ((S.representativesInSourceCell (D * d) E Q).image
        (S.sourceVertex D)).card) ≤
      d * (uniformOccupied X (D * d)).card + (uniformOccupied X D).card := by
  rw [uniformOccupied_mul]
  unfold sourceVertex representativesInSourceCell sourceCell
  simpa only [uniformKeyBand_mul, sourceBand_mul] using
    sum_card_child_vertices_in_occupied_parent_cells_le_of_child_bands
      (uniformOccupied X D) E (fun p => uniformKeyBand D p.1)
      (S.sourceBand D) hd

/-- An actual representative's source lies in the grid of the original
input. Its source vertex therefore belongs to the available gap slots. -/
theorem sourceVertex_mem_uniformGapSlots {n D : ℕ}
    {X : List (Fin n)} {S : RepresentativeSnapshot X} {p : Point n} (hp : S.IsRepresentative p)
    (hD : 0 < D) :
    S.sourceVertex D p ∈
      uniformGapSlots (uniformOccupied X D) (Multiscale.bandCount X.length D) := by
  let u := S.sourceBand D p
  let O := uniformOccupied X D
  obtain ⟨hpos, hlen⟩ := S.row_bounds _ hp.source_mem
  have hsource : (S.previousDate p - 1).toNat < X.length := by
    omega
  have hu : u < Multiscale.bandCount X.length D := by
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    apply lt_of_lt_of_le hsource
    simpa only [Nat.mul_comm] using Multiscale.bandCount_covers X.length D hD
  have hg : gapIndex O u (uniformKeyBand D p.1) ≤ (occupiedColumns O u).card :=
    Finset.card_filter_le _ _
  apply Finset.mem_biUnion.mpr
  refine ⟨u, Finset.mem_range.mpr hu, Finset.mem_image.mpr ?_⟩
  exact ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hg), rfl⟩

/-- Two representatives with receipts inside their empty parent source
gap's time band cannot share that parent vertex and child time band.
Disjoint rays would force one receipt's raw between the two targets,
placing an original inside the parent gap. -/
theorem eq_of_receipts_in_parent_source_time {n D d : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X}
    {leftward : Bool} {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D leftward E)
    {p q : Point n} (hp : p ∈ E) (hq : q ∈ E)
    (hep : S.sourceCell (D * d) p ∉ uniformOccupied X (D * d))
    (heq : S.sourceCell (D * d) q ∉ uniformOccupied X (D * d))
    (hrp : uniformTimeBand (D * d) p.2 = S.sourceBand (D * d) p)
    (hrq : uniformTimeBand (D * d) q.2 = S.sourceBand (D * d) q)
    (hchild : S.sourceBand D p = S.sourceBand D q)
    (hparent : S.sourceVertex (D * d) p =
      S.sourceVertex (D * d) q) : p = q := by
  by_contra hne
  let W := D * d
  let O := uniformOccupied X W
  let u := S.sourceBand W p
  let a := uniformKeyBand W p.1
  let b := uniformKeyBand W q.1
  have huq : S.sourceBand W q = u := (congrArg Prod.fst hparent).symm
  have hgap : SameEmptyGap O u a b := by
    refine ⟨hep, ?_, ?_⟩
    · change (b, S.sourceBand W q) ∉ O at heq
      rwa [huq] at heq
    · have hg := congrArg Prod.snd hparent
      change gapIndex O u a = gapIndex O (S.sourceBand W q) b at hg
      rwa [huq] at hg
  have hno := (sameEmptyGap_iff_no_occupied_between O u a b).mp hgap
  have hnobar : ∀ r ∈ E, uniformTimeBand W r.2 = u →
      min p.1 q.1 ≤ accessColAt X r ∧ accessColAt X r ≤ max p.1 q.1 → False := by
    intro r hr ht hkey
    have horig := S.originalAt_mem_initialGrid
      (mem_representatives.mp (hE.subset_representatives hr)).1
    have hocc : (uniformKeyBand W (accessColAt X r), u) ∈ O := by
      exact Finset.mem_image.mpr ⟨(accessColAt X r, r.2), horig, Prod.ext rfl ht⟩
    have hkb : min a b ≤ uniformKeyBand W (accessColAt X r) ∧
        uniformKeyBand W (accessColAt X r) ≤ max a b := by
      rcases le_total p.1 q.1 with h | h
      · have hband : a ≤ b := uniformKeyBand_monotone W h
        rw [min_eq_left hband, max_eq_right hband]
        rw [min_eq_left h, max_eq_right h] at hkey
        exact ⟨uniformKeyBand_monotone W hkey.1, uniformKeyBand_monotone W hkey.2⟩
      · have hband : b ≤ a := uniformKeyBand_monotone W h
        rw [min_eq_right hband, max_eq_left hband]
        rw [min_eq_right h, max_eq_left h] at hkey
        exact ⟨uniformKeyBand_monotone W hkey.1, uniformKeyBand_monotone W hkey.2⟩
    exact hno _ hkb hocc
  have hdisjoint := hE.rays_disjoint p hp q hq hne
    (child_vertex_eq_of_parent_vertex_eq hep heq hchild hparent)
  have hrq' : uniformTimeBand W q.2 = u := hrq.trans huq
  cases leftward
  · have hrightp := hE.rightward hp
    have hrightq := hE.rightward hq
    change RightRaysDisjoint X p q at hdisjoint
    rcases hdisjoint with h | h
    · exact hnobar q hq hrq' ⟨(min_le_left _ _).trans h, hrightq.le.trans (le_max_right _ _)⟩
    · exact hnobar p hp hrp ⟨(min_le_right _ _).trans h, hrightp.le.trans (le_max_left _ _)⟩
  · have hleftp : p.1 < accessColAt X p := of_decide_eq_true (hE.side p hp)
    have hleftq : q.1 < accessColAt X q := of_decide_eq_true (hE.side q hq)
    change accessColAt X p ≤ q.1 ∨ accessColAt X q ≤ p.1 at hdisjoint
    rcases hdisjoint with h | h
    · exact hnobar p hp hrp ⟨(min_le_left _ _).trans hleftp.le, h.trans (le_max_right _ _)⟩
    · exact hnobar q hq hrq' ⟨(min_le_right _ _).trans hleftq.le, h.trans (le_max_left _ _)⟩

/-- Receipts still in their empty parent source gap's time band cost
at most `d` times the number of available parent gap slots. -/
theorem card_representatives_in_parent_source_time_le {n D d : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X}
    {leftward : Bool} {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D leftward E)
    (hd : 0 < d)
    (hempty : ∀ p ∈ E, S.sourceCell (D * d) p ∉ uniformOccupied X (D * d))
    (hsame : ∀ p ∈ E, uniformTimeBand (D * d) p.2 = S.sourceBand (D * d) p) :
    E.card ≤ d * (Multiscale.bandCount X.length (D * d) + (uniformOccupied X (D * d)).card) := by
  let f : Point n → ℕ × (ℕ × ℕ) := fun p =>
    (S.sourceBand D p % d, S.sourceVertex (D * d) p)
  let G := uniformGapSlots (uniformOccupied X (D * d)) (Multiscale.bandCount X.length (D * d))
  have hmap : (↑E : Set (Point n)).MapsTo f ↑((Finset.range d).product G) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd),
      sourceVertex_mem_uniformGapSlots
        (mem_representatives.mp (hE.subset_representatives hp))
        (Nat.mul_pos hE.width_pos hd)⟩
  have hinj : (↑E : Set (Point n)).InjOn f := by
    intro p hp q hq hpq
    have hparent := congrArg Prod.snd hpq
    have hmod := congrArg Prod.fst hpq
    change S.sourceBand D p % d = S.sourceBand D q % d at hmod
    have hdiv := congrArg Prod.fst hparent
    change S.sourceBand (D * d) p =
      S.sourceBand (D * d) q at hdiv
    rw [sourceBand_mul, sourceBand_mul] at hdiv
    have hchild : S.sourceBand D p = S.sourceBand D q := by
      rw [← Nat.mod_add_div (S.sourceBand D p) d,
        ← Nat.mod_add_div (S.sourceBand D q) d, hmod, hdiv]
    exact eq_of_receipts_in_parent_source_time hE hp hq
      (hempty p hp) (hempty q hq) (hsame p hp) (hsame q hq) hchild hparent
  calc
    E.card ≤ ((Finset.range d).product G).card := Finset.card_le_card_of_injOn f hmap hinj
    _ = d * G.card := by
      change ((Finset.range d) ×ˢ G).card = _
      rw [Finset.card_product, Finset.card_range]
    _ ≤ _ := Nat.mul_le_mul_left d (card_uniformGapSlots_le _ _)
/-- The number of parent source vertices is bounded by the number of
time bands and occupied cells. -/
theorem card_image_sourceVertex_le {n D : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {leftward : Bool} {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D leftward E)
    {W : ℕ} (hW : 0 < W) :
    (E.image (S.sourceVertex W)).card ≤
      Multiscale.bandCount X.length W + (uniformOccupied X W).card := by
  apply le_trans _ (card_uniformGapSlots_le _ _)
  apply Finset.card_le_card
  intro u hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  exact sourceVertex_mem_uniformGapSlots
    (mem_representatives.mp (hE.subset_representatives hp)) hW

/-- The total number of child vertices used in the occupied parent cell
pieces is linear in the child grid width. -/
theorem sum_card_child_vertices_in_occupied_parent_cells_le_of_avoids
    {n D d r : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    (E : Finset (Point n)) (hlen : X.length = n)
    {π : Equiv.Perm (Fin r)} (hr : 2 ≤ r) (havoid : AvoidsPermutation π (initialGrid X))
    (hD : 0 < D) (hd : 0 < d) (hfactor : d ≤ Multiscale.bandCount X.length D) :
    (∑ Q ∈ uniformOccupied X (D * d),
      ((S.representativesInSourceCell (D * d) E Q).image
        (S.sourceVertex D)).card) ≤
      3 * permutationLinearConstant r * Multiscale.bandCount X.length D := by
  let C := permutationLinearConstant r
  let B := Multiscale.bandCount X.length D
  have hc := card_uniformOccupied_le hlen hr hD havoid
  have hp := card_uniformOccupied_le hlen hr (Nat.mul_pos hD hd) havoid
  have hmul := mul_parent_bandCount_le_twice_child hD hd hfactor
  calc
    _ ≤ d * (uniformOccupied X (D * d)).card + (uniformOccupied X D).card :=
      sum_card_child_vertices_in_occupied_parent_cells_le (S := S) E hd
    _ ≤ C * (d * Multiscale.bandCount X.length (D * d)) + C * B := by
      refine Nat.add_le_add ?_ hc
      rw [← Nat.mul_left_comm]
      exact Nat.mul_le_mul_left d hp
    _ ≤ C * (2 * B) + C * B := Nat.add_le_add_right (Nat.mul_le_mul_left C hmul) _
    _ = _ := by change C * (2 * B) + C * B = 3 * C * B; ring

/-- For originals avoiding a fixed pattern, the empty-source receipts
discarded within their parent time band cost at most a constant times
the number of child bands. -/
theorem card_representatives_in_parent_source_time_le_of_avoids
    {n D d r : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {leftward : Bool} {E : Finset (Point n)}
    (hE : S.IsCoarseRepresentativeFamily D leftward E) (hlen : X.length = n)
    {π : Equiv.Perm (Fin r)} (hr : 2 ≤ r) (havoid : AvoidsPermutation π (initialGrid X))
    (hd : 0 < d) (hfactor : d ≤ Multiscale.bandCount X.length D)
    (hempty : ∀ p ∈ E, S.sourceCell (D * d) p ∉ uniformOccupied X (D * d))
    (hsame : ∀ p ∈ E, uniformTimeBand (D * d) p.2 = S.sourceBand (D * d) p) :
    E.card ≤ 2 * (1 + permutationLinearConstant r) * Multiscale.bandCount X.length D := by
  let C := permutationLinearConstant r
  let B := Multiscale.bandCount X.length D
  let B' := Multiscale.bandCount X.length (D * d)
  have hp := card_uniformOccupied_le hlen hr (Nat.mul_pos hE.width_pos hd) havoid
  have hmul := mul_parent_bandCount_le_twice_child hE.width_pos hd hfactor
  calc
    _ ≤ d * (B' + (uniformOccupied X (D * d)).card) :=
      card_representatives_in_parent_source_time_le hE hd hempty hsame
    _ ≤ d * (B' + C * B') := Nat.mul_le_mul_left d (Nat.add_le_add_left hp _)
    _ = (1 + C) * (d * B') := by ring
    _ ≤ (1 + C) * (2 * B) := Nat.mul_le_mul_left _ hmul
    _ = _ := by change (1 + C) * (2 * B) = 2 * (1 + C) * B; ring

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
