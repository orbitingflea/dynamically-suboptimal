import DynamicallySuboptimal.PatternAvoidance.RepresentativeSnapshot
import DynamicallySuboptimal.Geometry.Grid

/-!
# Representatives in the ordinary Greedy execution

Use the accumulated history of the executable two-sided Greedy algorithm,
keeping exactly the positive access rows. The row visibility rule compares
the heights in the represented pre-row history. Discarding the nonpositive
rows clips those heights at zero. A touched key with a positive source
therefore remains a strict previous-date record.
-/

namespace DynamicallySuboptimal

open Snapshot

private theorem prior_mem_accumulatedHistoryFrom {n : ℕ}
    {P : History n} {h : HeightState n} {t : ℕ} {X : List (Fin n)} {p : Point n}
    (hp : p ∈ accumulatedHistoryFrom P h t X) (hlt : p.2 < (t : ℤ)) : p ∈ P :=
  (mem_accumulatedHistoryFrom_initial_or_row_ge hp).resolve_right hlt.not_ge

private theorem mem_touchSet_of_mem_accumulatedHistoryFrom_first_row {n : ℕ}
    {P : History n} {h : HeightState n} {t : ℕ} {a x : Fin n} {X : List (Fin n)}
    (below : HistoryBelow P t)
    (hx : (x, (t : ℤ)) ∈ accumulatedHistoryFrom P h t (a :: X)) :
    x ∈ touchSet h a := by
  rw [accumulatedHistoryFrom_cons] at hx
  have hadded := prior_mem_accumulatedHistoryFrom hx
    (show (t : ℤ) < ((t + 1 : ℕ) : ℤ) by omega)
  rcases mem_addRow.mp hadded with hxP | hxrow
  · exact False.elim (lt_irrefl (t : ℤ) (below _ hxP))
  · exact hxrow.1

private theorem greedy_previous_date_le_of_record {n : ℕ}
    {P : History n} {h : HeightState n} {t : ℕ} {a x z : Fin n} {X : List (Fin n)}
    (rep : Represents P h) (below : HistoryBelow P t) (hrecord : recordVisible h a x)
    (hz : keyBetween a x z) (hzx : z ≠ x) :
    let G := (accumulatedHistoryFrom P h t (a :: X)).filter (fun p => 0 < p.2)
    colHeightBelow G z (t : ℤ) ≤ colHeightBelow G x (t : ℤ) ∧
      (0 < colHeightBelow G x (t : ℤ) →
        colHeightBelow G z (t : ℤ) < colHeightBelow G x (t : ℤ)) ∧
      ∃ u, (x, u) ∈ accumulatedHistoryFrom P h t (a :: X) ∧ u < (t : ℤ) := by
  let G := (accumulatedHistoryFrom P h t (a :: X)).filter (fun p => 0 < p.2)
  obtain ⟨u, huP, hu⟩ := rep.2 x hrecord.2.1
  have col_le {y : Fin n} (v : ℤ)
      (hv : ∀ r ∈ colRowsBelow G y (t : ℤ), r ≤ v) :
      colHeightBelow G y (t : ℤ) ≤ max 0 v := by
    unfold colHeightBelow
    rw [Finset.fold_max_le]
    exact ⟨le_max_left _ _, fun r hr => (hv r hr).trans (le_max_right _ _)⟩
  have hxdate : colHeightBelow G x (t : ℤ) = max 0 u := by
    apply le_antisymm
    · apply col_le
      intro r hr
      obtain ⟨hm, hrt⟩ := mem_colRowsBelow.mp hr
      have hP := prior_mem_accumulatedHistoryFrom (Finset.mem_filter.mp hm).1 hrt
      have h := rep.1 (x, r) hP
      simpa only [Prod.fst, Prod.snd, hu, WithBot.coe_le_coe] using h
    · refine max_le (colHeightBelow_nonneg _ _ _) ?_
      by_cases hup : 0 < u
      · have huG : (x, u) ∈ G := Finset.mem_filter.mpr
          ⟨subset_accumulatedHistoryFrom P h t (a :: X) huP, hup⟩
        exact le_colHeightBelow_of_mem huG (below _ huP)
      · exact (le_of_not_gt hup).trans (colHeightBelow_nonneg _ _ _)
  have hzprev : ∀ r ∈ colRowsBelow G z (t : ℤ), r < u := by
    intro r hr
    obtain ⟨hm, hrt⟩ := mem_colRowsBelow.mp hr
    have hP := prior_mem_accumulatedHistoryFrom (Finset.mem_filter.mp hm).1 hrt
    have hlt := (rep.1 (z, r) hP).trans_lt (hrecord.2.2 z hz hzx)
    simpa only [Prod.fst, Prod.snd, hu, WithBot.coe_lt_coe] using hlt
  refine ⟨?_, ?_, u, subset_accumulatedHistoryFrom P h t (a :: X) huP, below _ huP⟩
  · rw [hxdate]
    exact col_le u (fun r hr => (hzprev r hr).le)
  · rw [hxdate]
    intro hpos
    have hu0 : 0 ≤ u := by omega
    rw [max_eq_right hu0] at hpos ⊢
    unfold colHeightBelow
    rw [Finset.fold_max_lt]
    exact ⟨hpos, hzprev⟩

private theorem greedy_previous_date_le_of_mem_accumulatedHistoryFrom {n : ℕ}
    {P : History n} {h : HeightState n} {t : ℕ} {X : List (Fin n)}
    {k : ℕ} {x z : Fin n} (rep : Represents P h) (below : HistoryBelow P t)
    (hk : k < X.length)
    (hx : (x, ((t + k : ℕ) : ℤ)) ∈ accumulatedHistoryFrom P h t X)
    (hne : x ≠ X[k]) (hz : keyBetween X[k] x z) (hzx : z ≠ x) :
    let G := (accumulatedHistoryFrom P h t X).filter (fun p => 0 < p.2)
    colHeightBelow G z ((t + k : ℕ) : ℤ) ≤ colHeightBelow G x ((t + k : ℕ) : ℤ) ∧
      (0 < colHeightBelow G x ((t + k : ℕ) : ℤ) →
        colHeightBelow G z ((t + k : ℕ) : ℤ) < colHeightBelow G x ((t + k : ℕ) : ℤ)) ∧
      ∃ u, (x, u) ∈ accumulatedHistoryFrom P h t X ∧ u < ((t + k : ℕ) : ℤ) := by
  induction X generalizing P h t k with
  | nil => simp at hk
  | cons a X ih =>
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero] at hx hne hz ⊢
      have ht := mem_touchSet_of_mem_accumulatedHistoryFrom_first_row below hx
      exact greedy_previous_date_le_of_record rep below
        ((mem_touchSet.mp ht).resolve_left hne) hz hzx
    | succ k =>
      rw [accumulatedHistoryFrom_cons] at hx ⊢
      simp only [List.getElem_cons_succ] at hne hz
      have hk' : k < X.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hk
      have ht : t + k.succ = t + 1 + k := by omega
      rw [ht] at hx ⊢
      exact ih (rep := rep.addRow_updateHeights (rep.freshAt below)) (below := addRow_historyBelow_succ below)
        hk' hx hne hz

/-- The positive rows of an ordinary Greedy run from a represented initial
history below row one. Negative and unseen dates both become zero in the
snapshot. The order of dates stays weakly increasing on every touched ray. -/
def greedyRepresentativeSnapshotFrom {n : ℕ} (initial : History n) (heights : HeightState n)
    (rep : Represents initial heights) (below : HistoryBelow initial 1)
    (X : List (Fin n)) : RepresentativeSnapshot X where
  grid := (accumulatedHistoryFrom initial heights 1 X).filter (fun p => 0 < p.2)
  row_bounds := by
    intro p hp
    obtain ⟨hmem, hpos⟩ := Finset.mem_filter.mp hp
    have hlt := accumulatedHistoryFrom_historyBelow X below p hmem
    constructor <;> omega
  weak_visibility := by
    intro p hp hneq z hz
    obtain ⟨hmem, hpos⟩ := Finset.mem_filter.mp hp
    have hlt := accumulatedHistoryFrom_historyBelow X below p hmem
    let k := (p.2 - 1).toNat
    have hk : k < X.length := by dsimp [k]; omega
    have hrow : p.2 = ((k + 1 : ℕ) : ℤ) := by dsimp [k]; omega
    have hraw := accessColAt_eq_getElem X hk hrow
    by_cases hzx : z = p.1
    · exact hzx ▸ le_rfl
    · have hr := greedy_previous_date_le_of_mem_accumulatedHistoryFrom (k := k)
        rep below hk (by simpa only [Nat.add_comm 1 k, ← hrow] using hmem)
        (by simpa only [hraw] using hneq) (by simpa only [hraw] using hz) hzx
      simpa only [Nat.add_comm 1 k, ← hrow] using hr.1

/-- A nonraw ordinary Greedy touch with a positive source is strictly
visible in the actual grid of access rows. -/
theorem strictPreviousRecord_of_mem_greedyRepresentativeSnapshotFrom {n : ℕ}
    {initial : History n} {heights : HeightState n}
    {rep : Represents initial heights} {below : HistoryBelow initial 1} {X : List (Fin n)}
    {p : Point n} (hp : p ∈ (greedyRepresentativeSnapshotFrom initial heights rep below X).grid)
    (hneq : p.1 ≠ accessColAt X p)
    (hpos : 0 < (greedyRepresentativeSnapshotFrom initial heights rep below X).previousDate p) :
    StrictPreviousRecord (greedyRepresentativeSnapshotFrom initial heights rep below X).grid
      (accessColAt X p) p.1 p.2 := by
  let S := greedyRepresentativeSnapshotFrom initial heights rep below X
  obtain ⟨hlo, hhi⟩ := S.row_bounds p hp
  let k := (p.2 - 1).toNat
  have hk : k < X.length := by dsimp [k]; omega
  have hrow : p.2 = ((k + 1 : ℕ) : ℤ) := by dsimp [k]; omega
  have hraw := accessColAt_eq_getElem X hk hrow
  have hmem := (Finset.mem_filter.mp hp).1
  refine ⟨hneq, hpos, ?_⟩
  intro z hz hzx
  have hr := greedy_previous_date_le_of_mem_accumulatedHistoryFrom (k := k)
    rep below hk (by simpa only [Nat.add_comm 1 k, ← hrow] using hmem)
    (by simpa only [hraw] using hneq) (by simpa only [hraw] using hz) hzx
  simpa only [greedyRepresentativeSnapshotFrom, Nat.add_comm 1 k, ← hrow] using
    hr.2.1 (by simpa only [S, greedyRepresentativeSnapshotFrom,
      RepresentativeSnapshot.previousDate, Nat.add_comm 1 k, ← hrow] using hpos)

/-- The representatives are exactly the positive-row nonoriginal touches
whose previous contact at the same key was also on a positive row. -/
theorem mem_greedyRepresentativeSnapshotFrom_representatives_iff {n : ℕ}
    {initial : History n} {heights : HeightState n}
    {rep : Represents initial heights} {below : HistoryBelow initial 1} {X : List (Fin n)}
    {p : Point n} :
    let S := greedyRepresentativeSnapshotFrom initial heights rep below X
    p ∈ S.representatives ↔ p ∈ S.grid ∧ p ∉ initialGrid X ∧ 0 < S.previousDate p := by
  let S := greedyRepresentativeSnapshotFrom initial heights rep below X
  change p ∈ S.representatives ↔ p ∈ S.grid ∧ p ∉ initialGrid X ∧ 0 < S.previousDate p
  rw [RepresentativeSnapshot.mem_representatives]
  constructor
  · intro hp
    exact ⟨hp.1, hp.2.1, hp.2.2.2.1⟩
  · rintro ⟨hp, hp0, hpos⟩
    refine ⟨hp, hp0, strictPreviousRecord_of_mem_greedyRepresentativeSnapshotFrom hp ?_ hpos⟩
    intro heq
    have horiginal := S.originalAt_mem_initialGrid hp
    apply hp0
    simpa only [← heq, Prod.eta] using horiginal

theorem card_grid_greedyRepresentativeSnapshotFrom {n : ℕ}
    (initial : History n) (heights : HeightState n) (rep : Represents initial heights)
    (below : HistoryBelow initial 1) (X : List (Fin n)) :
    (greedyRepresentativeSnapshotFrom initial heights rep below X).grid.card =
      positiveRowCostFrom heights X :=
  DynamicallySuboptimal.card_positive_accumulatedHistoryFrom_one (heights := heights) X below

end DynamicallySuboptimal
