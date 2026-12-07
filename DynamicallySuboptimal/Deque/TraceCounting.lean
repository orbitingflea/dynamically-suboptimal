import DynamicallySuboptimal.Deque.SnapshotCounting

/-! Rowwise weak visibility and an amortized bound on visits with tied dates. -/

namespace DynamicallySuboptimal.Deque

open Snapshot DynamicallySuboptimal.Geometry

/-- A recorded operation, with the keys eligible to pay for a tied visit on this row. -/
structure MarkedRow (n : ℕ) where
  request : Fin n
  marks : Finset (Fin n)
  charged : Finset (Fin n)

namespace MarkedRow

variable {n : ℕ}

def history (past : History n) (t : ℕ) (rows : List (MarkedRow n)) : History n :=
  historyFromTrace past t (rows.map marks)

/-- The current potential plus the cost pays for charges and the next potential.
The visibility tests see only the previously recorded operations. -/
def Certified (past : History n) (t credit : ℕ) : List (MarkedRow n) → Prop
  | [] => True
  | r :: rs =>
    (∀ x ∈ r.marks, x ≠ r.request → WeakPreviousRecord past r.request x t) ∧
    (∀ x ∈ r.marks, x ≠ r.request → 0 < colHeightBelow past x t →
      x ∉ r.charged → StrictPreviousRecord past r.request x t) ∧
    ∃ available, 2 * (r.charged.card + available) ≤ r.marks.card + 2 * credit ∧
      Certified (addRow past r.marks t) (t+1) available rs

theorem height_before (past : History n) (t : ℕ) (rows : List (MarkedRow n)) (x : Fin n) :
    colHeightBelow (history past t rows) x t = colHeightBelow past x t := by
  unfold colHeightBelow
  congr 1
  ext d
  rw [mem_colRowsBelow, mem_colRowsBelow]
  constructor <;> rintro ⟨h, hlt⟩
  · exact ⟨(mem_historyFromTrace_iff_of_lt past t _ hlt).mp h, hlt⟩
  · exact ⟨(mem_historyFromTrace_iff_of_lt past t _ hlt).mpr h, hlt⟩

private theorem records {past : History n} {t credit : ℕ} {rows : List (MarkedRow n)}
    (h : Certified past t credit rows) (k : ℕ) (hk : k < rows.length)
    {x : Fin n} (hx : x ∈ rows[k].marks) (hn : x ≠ rows[k].request) :
    let G := history past t rows
    let r := rows[k]
    WeakPreviousRecord G r.request x (t+k : ℕ) ∧
      (0 < colHeightBelow G x (t+k : ℕ) → x ∉ r.charged →
        StrictPreviousRecord G r.request x (t+k : ℕ)) := by
  induction rows generalizing past t k credit with
  | nil => simp at hk
  | cons r rs ih =>
    obtain ⟨hw, hs, av, _, htail⟩ := h
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      have hh := height_before past t (r :: rs)
      simpa only [WeakPreviousRecord, StrictPreviousRecord, hh] using
        (And.intro (hw _ hx hn) (hs _ hx hn))
    | succ k =>
      have hrec := ih htail k (by simpa using hk) hx hn
      simpa only [history, List.map_cons, historyFromTrace, List.getElem_cons_succ,
        Nat.add_right_comm t 1 k, Nat.add_assoc] using hrec

theorem charge_budget {past : History n} {t credit : ℕ} {rows : List (MarkedRow n)}
    (h : Certified past t credit rows) :
    2 * (rows.map (fun r => r.charged.card)).sum ≤
      (rows.map (fun r => r.marks.card)).sum + 2 * credit := by
  induction rows generalizing past t credit with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨_, _, av, he, htail⟩ := h
    have := ih htail
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Assemble the final snapshot from the checks made before each operation. -/
def snapshot (rows : List (MarkedRow n)) (h : Certified ∅ 1 0 rows) :
    RepresentativeSnapshot (rows.map request) where
  grid := history ∅ 1 rows
  row_bounds := by
    intro p hp
    obtain hp | ⟨k,hk,_,ht⟩ := (mem_historyFromTrace _ _ _ _).mp hp
    · exact (Finset.notMem_empty _ hp).elim
    · simp only [List.length_map] at hk ⊢
      omega
  weak_visibility := by
    intro p hp hn
    obtain hp | ⟨k,hk,hx,ht⟩ := (mem_historyFromTrace _ _ _ _).mp hp
    · exact (Finset.notMem_empty _ hp).elim
    simp only [List.length_map, List.getElem_map] at hk hx
    have ht' : p.2 = ((k+1 : ℕ) : ℤ) := by omega
    have hraw := accessColAt_eq_getElem (rows.map request) (by simpa using hk) ht'
    rw [List.getElem_map] at hraw
    rw [hraw] at hn ⊢
    rw [ht]
    exact (records h k hk hx hn).1

theorem twice_tiedMarks_le (rows : List (MarkedRow n)) (h : Certified ∅ 1 0 rows) :
    2 * (snapshot rows h).tiedMarks.card ≤ (snapshot rows h).grid.card := by
  let chargedGrid := historyFromTrace (∅ : History n) 1 (rows.map charged)
  have sub : (snapshot rows h).tiedMarks ⊆ chargedGrid := by
    intro p hp
    obtain ⟨hg,hnot,hpos,hfail⟩ := RepresentativeSnapshot.mem_tiedMarks.mp hp
    obtain he | ⟨k,hk,hx,ht⟩ := (mem_historyFromTrace _ _ _ _).mp hg
    · exact (Finset.notMem_empty _ he).elim
    simp only [List.length_map, List.getElem_map] at hk hx
    have ht' : p.2 = ((k+1 : ℕ) : ℤ) := by omega
    have hraw := accessColAt_eq_getElem (rows.map request) (by simpa using hk) ht'
    rw [List.getElem_map] at hraw
    have hn : p.1 ≠ rows[k].request := by
      intro he
      exact hnot (mem_initialGrid_iff.mpr ⟨k, by simpa using hk, Prod.ext (by simpa using he) ht'⟩)
    apply (mem_historyFromTrace _ _ _ _).mpr
    refine Or.inr ⟨k, by simpa using hk, ?_, ht⟩
    rw [List.getElem_map]
    by_contra hncharge
    apply hfail
    refine ⟨hg,hnot,?_⟩
    rw [hraw, ht]
    exact (records h k hk hx hn).2
      (by simpa only [RepresentativeSnapshot.previousDate, snapshot, ← ht] using hpos) hncharge
  have hc := Finset.card_le_card sub
  dsimp only [chargedGrid] at hc
  rw [card_historyFromTrace_empty] at hc
  change 2 * _ ≤ (historyFromTrace ∅ 1 (rows.map marks)).card
  rw [card_historyFromTrace_empty]
  simp only [List.map_map, Function.comp_def] at hc ⊢
  have hb := charge_budget h
  omega

/-- The constant is independent of the initial tree, row data, and input length. -/
theorem exists_linear_cost {s : ℕ} (π : Equiv.Perm (Fin s)) :
    ∃ C : ℕ, ∀ {n : ℕ} (rows : List (MarkedRow n)),
      Certified ∅ 1 0 rows → IsStrictPermutation (rows.map request) →
      AvoidsPermutation π (initialGrid (rows.map request)) →
      (rows.map (fun r => r.marks.card)).sum ≤ C * rows.length := by
  obtain ⟨C,hC⟩ := RepresentativeSnapshot.exists_card_snapshot_le_mul_length_of_half_tied π
  refine ⟨C, fun rows h hp ha => ?_⟩
  have bound := hC _ _ (snapshot rows h) hp ha (twice_tiedMarks_le rows h)
  simpa only [snapshot, history, card_historyFromTrace_empty, List.length_map, List.map_map,
    Function.comp_def] using bound

end MarkedRow
end DynamicallySuboptimal.Deque
