import DynamicallySuboptimal.Geometry.History
import DynamicallySuboptimal.Geometry.Execution
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Nat.Cast.Order.Basic

namespace DynamicallySuboptimal

/-! # Accumulated geometric histories

This module connects the executable height-profile implementation of Greedy
to the finite point set accumulated by the geometric sweep.  The initial
history is arbitrary: the only hypotheses are that its supplied frontier is
exact and that it lies below the first row of the run.
-/

/-! ## One-row geometry -/

@[simp]
theorem mem_rowPoints {n : ℕ} {touched : Finset (Fin n)} {t : ℕ}
    {point : Point n} :
    point ∈ rowPoints touched t ↔
      point.1 ∈ touched ∧ point.2 = (t : ℤ) := by
  simp only [rowPoints, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hpoint⟩
    subst point
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, hrow⟩
    exact ⟨point.1, hx, Prod.ext rfl hrow.symm⟩

@[simp]
theorem mem_addRow {n : ℕ} {points : History n}
    {touched : Finset (Fin n)} {t : ℕ} {point : Point n} :
    point ∈ addRow points touched t ↔
      point ∈ points ∨ (point.1 ∈ touched ∧ point.2 = (t : ℤ)) := by
  simp [addRow]

theorem rowPoint_mem_addRow {n : ℕ} (points : History n)
    {touched : Finset (Fin n)} {t : ℕ} {x : Fin n}
    (hx : x ∈ touched) :
    (x, (t : ℤ)) ∈ addRow points touched t := by
  simp [hx]

/-! ## Finite accumulated runs -/

/-- Point history obtained by adding each simultaneous Greedy row to `points`. -/
def accumulatedHistoryFrom {n : ℕ} (points : History n)
    (heights : HeightState n) (startRow : ℕ) :
    List (Fin n) → History n
  | [] => points
  | access :: accesses =>
      let step := greedyStep heights access startRow
      accumulatedHistoryFrom
        (addRow points step.touched startRow)
        step.heights (startRow + 1) accesses

@[simp]
theorem accumulatedHistoryFrom_nil {n : ℕ} (points : History n)
    (heights : HeightState n) (startRow : ℕ) :
    accumulatedHistoryFrom points heights startRow [] = points := by
  rfl

@[simp]
theorem accumulatedHistoryFrom_cons {n : ℕ} (points : History n)
    (heights : HeightState n) (startRow : ℕ) (access : Fin n)
    (accesses : List (Fin n)) :
    accumulatedHistoryFrom points heights startRow (access :: accesses) =
      accumulatedHistoryFrom
        (addRow points (touchSet heights access) startRow)
        (greedyStep heights access startRow).heights
        (startRow + 1) accesses := by
  rfl

/-- The supplied initial history remains a subset of the final history. -/
theorem subset_accumulatedHistoryFrom {n : ℕ} (points : History n)
    (heights : HeightState n) (startRow : ℕ) (accesses : List (Fin n)) :
    points ⊆ accumulatedHistoryFrom points heights startRow accesses := by
  induction accesses generalizing points heights startRow with
  | nil => simp
  | cons access accesses ih =>
      exact Finset.subset_union_left.trans
        (ih (points := addRow points (touchSet heights access) startRow)
          (heights := (greedyStep heights access startRow).heights)
          (startRow := startRow + 1))

/-- The final finite history lies below the first unused row. -/
theorem accumulatedHistoryFrom_historyBelow {n : ℕ}
    {points : History n} {heights : HeightState n} {startRow : ℕ}
    (accesses : List (Fin n)) (below : HistoryBelow points startRow) :
    HistoryBelow (accumulatedHistoryFrom points heights startRow accesses)
      (startRow + accesses.length) := by
  induction accesses generalizing points heights startRow with
  | nil => simpa
  | cons access accesses ih =>
      have nextBelow :
          HistoryBelow (addRow points (touchSet heights access) startRow)
            (startRow + 1) :=
        addRow_historyBelow_succ below
      have htail := ih
        (points := addRow points (touchSet heights access) startRow)
        (heights := (greedyStep heights access startRow).heights)
        (startRow := startRow + 1) nextBelow
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail

/-! ## Exact charged cardinality -/

@[simp]
theorem card_rowPoints {n : ℕ} (touched : Finset (Fin n)) (t : ℕ) :
    (rowPoints touched t).card = touched.card := by
  unfold rowPoints
  apply Finset.card_image_of_injective
  intro first second heq
  exact congrArg Prod.fst heq

/-- A fresh row contributes exactly one new point per touched column. -/
theorem card_addRow {n : ℕ} {points : History n}
    (touched : Finset (Fin n)) {t : ℕ} (below : HistoryBelow points t) :
    (addRow points touched t).card = points.card + touched.card := by
  rw [addRow, Finset.card_union_of_disjoint, card_rowPoints]
  rw [Finset.disjoint_left]
  intro point hpoint hrow
  have heq : point.2 = (t : ℤ) := (mem_rowPoints.mp hrow).2
  exact (ne_of_lt (below point hpoint)) heq

/-- Total cardinality is the initial cardinality plus the exact executable
touch-trace cost. -/
theorem card_accumulatedHistoryFrom {n : ℕ}
    {points : History n} {heights : HeightState n} {startRow : ℕ}
    (accesses : List (Fin n)) (below : HistoryBelow points startRow) :
    (accumulatedHistoryFrom points heights startRow accesses).card =
      points.card + traceCost (runFrom heights startRow accesses).trace := by
  induction accesses generalizing points heights startRow with
  | nil => simp [runFrom]
  | cons access accesses ih =>
      have nextBelow :
          HistoryBelow (addRow points (touchSet heights access) startRow)
            (startRow + 1) :=
        addRow_historyBelow_succ below
      rw [accumulatedHistoryFrom_cons]
      rw [ih (below := nextBelow)]
      rw [card_addRow (touchSet heights access) below]
      simp [runFrom, Nat.add_assoc]

/-- A point in the final history is either initial or lies on a generated row
at or after the starting row. -/
theorem mem_accumulatedHistoryFrom_initial_or_row_ge {n : ℕ}
    {points : History n} {heights : HeightState n} {startRow : ℕ}
    {accesses : List (Fin n)} {point : Point n}
    (hpoint : point ∈ accumulatedHistoryFrom points heights startRow accesses) :
    point ∈ points ∨ (startRow : ℤ) ≤ point.2 := by
  induction accesses generalizing points heights startRow with
  | nil => exact Or.inl hpoint
  | cons access accesses ih =>
      have htail := ih
        (points := addRow points (touchSet heights access) startRow)
        (heights := (greedyStep heights access startRow).heights)
        (startRow := startRow + 1) hpoint
      rcases htail with hadded | hlater
      · rcases (mem_addRow.mp hadded) with hinitial | hrow
        · exact Or.inl hinitial
        · exact Or.inr (by rw [hrow.2])
      · right
        have hnat : startRow ≤ startRow + 1 := Nat.le_succ _
        have hcast : (startRow : ℤ) ≤ ((startRow + 1 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        exact hcast.trans hlater

/-- For a genuine positive-row run, the free/nonpositive part of the final
history is exactly the entire initial history. -/
theorem filter_nonpositive_accumulatedHistoryFrom_one {n : ℕ}
    {points : History n} (heights : HeightState n)
    (accesses : List (Fin n)) (below : HistoryBelow points 1) :
    (accumulatedHistoryFrom points heights 1 accesses).filter
        (fun point => point.2 ≤ 0) = points := by
  ext point
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hpoint, hnonpositive⟩
    rcases mem_accumulatedHistoryFrom_initial_or_row_ge hpoint with
      hinitial | hpositive
    · exact hinitial
    · omega
  · intro hpoint
    exact ⟨subset_accumulatedHistoryFrom points heights 1 accesses hpoint,
      by have := below point hpoint; omega⟩

/-- Exact positive-row/cardinality identity: the geometric history generated
from a history below row one has precisely the executable Greedy cost many
positive points. -/
theorem card_positive_accumulatedHistoryFrom_one {n : ℕ}
    {points : History n} {heights : HeightState n}
    (accesses : List (Fin n)) (below : HistoryBelow points 1) :
    ((accumulatedHistoryFrom points heights 1 accesses).filter
        (fun point => 0 < point.2)).card =
      positiveRowCostFrom heights accesses := by
  let final := accumulatedHistoryFrom points heights 1 accesses
  have htotal := card_accumulatedHistoryFrom
    (heights := heights) accesses below
  have hnonpositive :
      (final.filter (fun point => ¬ 0 < point.2)).card = points.card := by
    have heq :
        final.filter (fun point => ¬ 0 < point.2) =
          final.filter (fun point => point.2 ≤ 0) := by
      ext point
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hmem, hnot⟩
        exact ⟨hmem, le_of_not_gt hnot⟩
      · rintro ⟨hmem, hle⟩
        exact ⟨hmem, not_lt_of_ge hle⟩
    rw [heq]
    rw [filter_nonpositive_accumulatedHistoryFrom_one heights accesses below]
  have hpartition :=
    Finset.card_filter_add_card_filter_not
      (s := final) (p := fun point : Point n => 0 < point.2)
  unfold positiveRowCostFrom
  dsimp [final] at htotal hnonpositive hpartition ⊢
  omega

end DynamicallySuboptimal
