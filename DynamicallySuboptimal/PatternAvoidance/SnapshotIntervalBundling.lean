import DynamicallySuboptimal.PatternAvoidance.SnapshotCoarseProfile
import DynamicallySuboptimal.PatternAvoidance.ExtendedRepresentativeRays
import DynamicallySuboptimal.PatternAvoidance.IntervalBundling

/-! Greedy bundling in either orientation of a fixed representative snapshot. -/

namespace DynamicallySuboptimal.Snapshot

open DynamicallySuboptimal.Geometry

namespace RepresentativeSnapshot

/-- In each fixed child time band, one empty parent gap has only one
child source gap. Both empty parent cells are explicit because a child
empty cell may become occupied after coarsening. -/
theorem child_vertex_eq_of_parent_vertex_eq {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {D d : ℕ} {p q : Point n}
    (hp : (uniformKeyBand (D * d) p.1, S.sourceBand (D * d) p) ∉
      uniformOccupied X (D * d))
    (hq : (uniformKeyBand (D * d) q.1, S.sourceBand (D * d) q) ∉
      uniformOccupied X (D * d))
    (hchild : S.sourceBand D p = S.sourceBand D q)
    (hparent : S.sourceVertex (D * d) p =
      S.sourceVertex (D * d) q) :
    S.sourceVertex D p = S.sourceVertex D q := by
  have hparentRow : S.sourceBand (D * d) p =
      S.sourceBand (D * d) q := congrArg Prod.fst hparent
  have hparentGap := congrArg Prod.snd hparent
  have hgap : SameEmptyGap (uniformOccupied X (D * d))
      (S.sourceBand (D * d) p)
      (uniformKeyBand (D * d) p.1) (uniformKeyBand (D * d) q.1) := by
    refine ⟨hp, ?_, ?_⟩
    · simpa only [hparentRow] using hq
    · simpa only [sourceVertex, hparentRow] using hparentGap
  rw [uniformOccupied_mul, uniformKeyBand_mul, uniformKeyBand_mul, sourceBand_mul] at hgap
  have hchildGap := sameEmptyGap_of_image_refinement (uniformOccupied X D)
    (fun j => j / d) (fun j => j / d) (fun _ _ h => Nat.div_le_div_right h) hgap
  apply Prod.ext hchild
  change gapIndex _ _ _ = gapIndex _ _ _
  simpa only [hchild] using hchildGap.2.2

/-- Extended intervals in one parent vertex with the same child time
band are disjoint after taking one target per child vertex and parent key band. -/
theorem extendedRepresentative_disjoint_of_same_parent_child {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {D d : ℕ} {E : Finset (Point n)}
    (hE : S.IsCoarseRepresentativeFamily D false E) (hd : 0 < d)
    (hempty : ∀ p ∈ E,
      (uniformKeyBand (D * d) p.1, S.sourceBand (D * d) p) ∉
        uniformOccupied X (D * d))
    (hbandInj : ∀ p ∈ E, ∀ q ∈ E,
      S.sourceVertex D p = S.sourceVertex D q →
      uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q)
    {p q : Point n} (hp : p ∈ E) (hq : q ∈ E) (hpq : p ≠ q)
    (hparent : S.sourceVertex (D * d) p =
      S.sourceVertex (D * d) q)
    (hchild : S.sourceBand D p = S.sourceBand D q) :
    extendedRepresentativeRight p ≤ extendedRepresentativeLeft X (D * d) q ∨
      extendedRepresentativeRight q ≤ extendedRepresentativeLeft X (D * d) p := by
  have hv := child_vertex_eq_of_parent_vertex_eq (hempty p hp) (hempty q hq) hchild hparent
  exact extendedRepresentative_disjoint (Nat.mul_pos hE.width_pos hd)
    (hE.rightward hp) (hE.rightward hq) (hE.rays_disjoint p hp q hq hpq hv)
    (fun h => hpq (hbandInj p hp q hq hv h))

/-- At one parent source vertex, greedily bundle the actual extended
rays. The selected actual representatives satisfy both parent-family
conditions. A child time band contributes at most one interval to each
bundle. The hypotheses on emptiness, receipt dates, and parent-band
simplicity describe the family after the earlier filtering steps. -/
theorem exists_parent_intervalBundling {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {D d : ℕ} {E : Finset (Point n)}
    (hE : S.IsCoarseRepresentativeFamily D false E) (hd : 0 < d)
    (hempty : ∀ p ∈ E,
      (uniformKeyBand (D * d) p.1, S.sourceBand (D * d) p) ∉
        uniformOccupied X (D * d))
    (hafter : ∀ p ∈ E, S.sourceBand (D * d) p <
      uniformTimeBand (D * d) p.2)
    (hvertex : ∀ p ∈ E, ∀ q ∈ E,
      S.sourceVertex (D * d) p = S.sourceVertex (D * d) q)
    (hbandInj : ∀ p ∈ E, ∀ q ∈ E,
      S.sourceVertex D p = S.sourceVertex D q →
      uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q) :
    ∃ B : IntervalBundling E (extendedRepresentativeLeft X (D * d))
        extendedRepresentativeRight,
      S.IsCoarseRepresentativeFamily (D * d) false B.representatives ∧
      ∀ c, Set.InjOn (S.sourceBand D) (B.bundle c) := by
  classical
  obtain ⟨B⟩ := exists_intervalBundling E (extendedRepresentativeLeft X (D * d))
    extendedRepresentativeRight (fun p _ => extendedRepresentative_proper X (D * d) p)
  have hW : 0 < D * d := Nat.mul_pos hE.width_pos hd
  have hsameSourceDisjoint : ∀ p ∈ E, ∀ q ∈ E, p ≠ q →
      S.sourceBand D p = S.sourceBand D q →
      extendedRepresentativeRight p ≤ extendedRepresentativeLeft X (D * d) q ∨
        extendedRepresentativeRight q ≤ extendedRepresentativeLeft X (D * d) p := by
    intro p hp q hq hpq hsource
    exact extendedRepresentative_disjoint_of_same_parent_child hE hd hempty hbandInj hp hq hpq
      (hvertex p hp q hq) hsource
  refine ⟨B, ?_, fun c => B.source_injOn_bundle _ hsameSourceDisjoint c⟩
  refine {
    width_pos := hW
    subset_representatives := Finset.Subset.trans B.representatives_subset hE.subset_representatives
    side := fun p hp => hE.side p (B.representatives_subset hp)
    source_empty := fun p hp => hempty p (B.representatives_subset hp)
    receipt_after := fun p hp => hafter p (B.representatives_subset hp)
    rays_disjoint := ?_
    key_band_inj := ?_ }
  · intro p hp q hq hpq _
    exact rightRaysDisjoint_of_extended (B.representatives_disjoint p hp q hq hpq)
  · intro p hp q hq _ hband
    exact B.band_injOn (fun p => uniformKeyBand (D * d) p.1)
      (fun K => 2 * ((K * (D * d) : ℕ) : ℤ))
      (fun p _ => extendedRepresentative_contains_first X (D * d) p) hp hq hband

end RepresentativeSnapshot

end DynamicallySuboptimal.Snapshot
