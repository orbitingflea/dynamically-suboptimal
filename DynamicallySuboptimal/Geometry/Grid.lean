import DynamicallySuboptimal.Geometry.Accumulated
import DynamicallySuboptimal.Geometry.History
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring.RingNF

/-!
# Core Grid, Column Heights, and Reflection Primitives

Shared geometric primitives for access grids, column heights below a row,
and horizontal reflection.
-/

namespace DynamicallySuboptimal

/-! ## Horizontal Reflection of Points and Histories -/

def reflectPoint {n : ℕ} (p : Point n) : Point n := (p.1.rev, p.2)

@[simp] theorem reflectPoint_reflectPoint {n : ℕ} (p : Point n) :
    reflectPoint (reflectPoint p) = p := by simp [reflectPoint]

theorem reflectPoint_injective (n : ℕ) :
    Function.Injective (reflectPoint : Point n → Point n) :=
  Function.Involutive.injective reflectPoint_reflectPoint

@[simp] theorem reflectPoint_inj {n : ℕ} {a b : Point n} :
    reflectPoint a = reflectPoint b ↔ a = b := (reflectPoint_injective n).eq_iff

def reflectHistory {n : ℕ} (P : History n) : History n := P.image reflectPoint

@[simp] theorem mem_reflectHistory {n : ℕ} {P : History n} {p : Point n} :
    reflectPoint p ∈ reflectHistory P ↔ p ∈ P := by
  simp [reflectHistory]

@[simp] theorem reflectHistory_reflectHistory {n : ℕ} (P : History n) :
    reflectHistory (reflectHistory P) = P := by
  simp [reflectHistory, Finset.image_image, Function.comp_def]

@[simp] theorem card_reflectHistory {n : ℕ} (P : History n) :
    (reflectHistory P).card = P.card := Finset.card_image_of_injective _ (reflectPoint_injective n)

@[simp] theorem keyBetween_rev {n : ℕ} (a b p : Fin n) :
    keyBetween a.rev b.rev p.rev ↔ keyBetween a b p := by
  simp only [keyBetween, min_le_iff, le_max_iff, Fin.rev_le_rev]
  tauto

/-! ## Row-Trace Accumulation -/

/-- Accumulate a row trace into a geometric `History n` starting at `startRow`. -/
def historyFromTrace {n : ℕ} (initPoints : History n) (startRow : ℕ) :
    List (Finset (Fin n)) → History n
  | [] => initPoints
  | R :: rows =>
      historyFromTrace (addRow initPoints R startRow) (startRow + 1) rows

theorem mem_historyFromTrace {n : ℕ} (initPoints : History n) (startRow : ℕ)
    (rows : List (Finset (Fin n))) (p : Point n) :
    p ∈ historyFromTrace initPoints startRow rows ↔
      p ∈ initPoints ∨
        ∃ (k : ℕ) (hk : k < rows.length),
          p.1 ∈ rows[k]'hk ∧ p.2 = ((startRow + k : ℕ) : ℤ) := by
  induction rows generalizing initPoints startRow with
  | nil =>
    simp [historyFromTrace]
  | cons R rows ih =>
    rw [historyFromTrace, ih]
    simp only [mem_addRow, List.length_cons]
    constructor
    · rintro ((hp | ⟨hp1, hp2⟩) | ⟨k, hk, hp1, hp2⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨0, Nat.zero_lt_succ _, hp1, by simpa using hp2⟩
      · refine Or.inr ⟨k + 1, Nat.succ_lt_succ hk, hp1, ?_⟩
        rw [hp2]
        push_cast
        ring
    · rintro (hp | ⟨k, hk, hp1, hp2⟩)
      · exact Or.inl (Or.inl hp)
      · cases k with
        | zero =>
          exact Or.inl (Or.inr ⟨hp1, by simpa using hp2⟩)
        | succ k =>
          refine Or.inr ⟨k, Nat.lt_of_succ_lt_succ hk, hp1, ?_⟩
          rw [hp2]
          push_cast
          ring

theorem mem_historyFromTrace_iff_of_lt {n : ℕ} (initPoints : History n) (startRow : ℕ)
    (rows : List (Finset (Fin n))) {p : Point n} (hp : p.2 < (startRow : ℤ)) :
    p ∈ historyFromTrace initPoints startRow rows ↔ p ∈ initPoints := by
  rw [mem_historyFromTrace]
  constructor
  · rintro (h | ⟨k, _, _, hrow⟩)
    · exact h
    · omega
  · exact Or.inl

theorem card_historyFromTrace {n : ℕ} {points : History n} {startRow : ℕ}
    (below : HistoryBelow points startRow) (rows : List (Finset (Fin n))) :
    (historyFromTrace points startRow rows).card =
      points.card + (rows.map Finset.card).sum := by
  induction rows generalizing points startRow with
  | nil => simp [historyFromTrace]
  | cons R rows ih =>
    rw [historyFromTrace, ih (addRow_historyBelow_succ below), card_addRow R below]
    simp [Nat.add_assoc]

theorem card_historyFromTrace_empty {n : ℕ} (startRow : ℕ) (rows : List (Finset (Fin n))) :
    (historyFromTrace (∅ : History n) startRow rows).card =
      (rows.map Finset.card).sum := by
  simpa using card_historyFromTrace (by simp [HistoryBelow] : HistoryBelow (∅ : History n) startRow) rows

theorem historyBelow_empty (n startRow : ℕ) : HistoryBelow (∅ : History n) startRow := by
  simp [HistoryBelow]

theorem represents_emptyHeights (n : ℕ) : Represents (∅ : History n) (emptyHeights n) := by
  simp [Represents, emptyHeights]

namespace Snapshot

/-! ## Access Grids and Strict Permutations -/

/-- Initial grid `G₀` of an access sequence `accesses = [x₁, ..., xₘ]`, placing
`(xᵢ, i)` on 1-indexed row `i`. -/
def initialGrid {n : ℕ} (accesses : List (Fin n)) : History n :=
  (List.range accesses.length).toFinset.biUnion fun idx =>
    match accesses[idx]? with
    | some x => {(x, ((idx + 1 : ℕ) : ℤ))}
    | none => ∅

theorem mem_initialGrid_iff {n : ℕ} {accesses : List (Fin n)} {p : Point n} :
    p ∈ initialGrid accesses ↔
      ∃ (idx : ℕ) (hidx : idx < accesses.length),
        p = (accesses[idx]'hidx, ((idx + 1 : ℕ) : ℤ)) := by
  unfold initialGrid
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_range]
  constructor
  · rintro ⟨idx, hidx, hp⟩
    rw [List.getElem?_eq_getElem hidx] at hp
    exact ⟨idx, hidx, Finset.mem_singleton.mp hp⟩
  · rintro ⟨idx, hidx, rfl⟩
    refine ⟨idx, hidx, ?_⟩
    rw [List.getElem?_eq_getElem hidx]
    exact Finset.mem_singleton_self _

@[simp]
theorem card_initialGrid {n : ℕ} (X : List (Fin n)) :
    (initialGrid X).card = X.length := by
  let f : Fin X.length → Point n := fun i => (X[i.val], ((i.val + 1 : ℕ) : ℤ))
  have hinj : Function.Injective f := by
    intro i j h
    have hrow := congrArg Prod.snd h
    exact Fin.ext (by dsimp [f] at hrow; omega)
  have heq : initialGrid X = Finset.univ.image f := by
    ext p
    rw [mem_initialGrid_iff, Finset.mem_image]
    constructor
    · rintro ⟨idx, hidx, rfl⟩
      exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨i.val, i.isLt, rfl⟩
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- An access sequence `accesses : List (Fin n)` is a strict permutation of `Fin n` if it contains
no duplicate keys (`accesses.Nodup`) and has length `n`. -/
def IsStrictPermutation {n : ℕ} (accesses : List (Fin n)) : Prop :=
  accesses.Nodup ∧ accesses.length = n

theorem pos_row_of_mem_initialGrid {n : ℕ} {accesses : List (Fin n)} {p : Point n}
    (hp : p ∈ initialGrid accesses) : 0 < p.2 := by
  rcases mem_initialGrid_iff.mp hp with ⟨idx, _, rfl⟩
  omega

theorem row_bounds_of_mem_initialGrid {n : ℕ} {accesses : List (Fin n)} {p : Point n}
    (hp : p ∈ initialGrid accesses) : 1 ≤ p.2 ∧ p.2 ≤ accesses.length := by
  rcases mem_initialGrid_iff.mp hp with ⟨idx, hidx, rfl⟩
  constructor <;> omega

/-! ## Column Heights Below a Row -/

/-- The set of row coordinates `r < y` of points in `G` lying in column `u`. -/
def colRowsBelow {n : ℕ} (G : History n) (u : Fin n) (y : ℤ) : Finset ℤ :=
  (G.filter (fun p => p.1 = u ∧ p.2 < y)).image Prod.snd

@[simp]
theorem mem_colRowsBelow {n : ℕ} {G : History n} {u : Fin n} {y r : ℤ} :
    r ∈ colRowsBelow G u y ↔ (u, r) ∈ G ∧ r < y := by
  unfold colRowsBelow
  simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨x', r', ⟨hmem, rfl, hlt⟩, rfl⟩
    exact ⟨hmem, hlt⟩
  · rintro ⟨hmem, hlt⟩
    exact ⟨u, r, ⟨hmem, rfl, hlt⟩, rfl⟩

/-- Column height `h_{<y}(u)` in grid `G`: the maximum row `r < y` with `(u, r) ∈ G`,
or `0` if column `u` has no positive-row points strictly below `y`. -/
def colHeightBelow {n : ℕ} (G : History n) (u : Fin n) (y : ℤ) : ℤ :=
  (colRowsBelow G u y).fold max 0 id

theorem le_colHeightBelow_of_mem {n : ℕ} {G : History n} {u : Fin n} {y r : ℤ}
    (hmem : (u, r) ∈ G) (hlt : r < y) :
    r ≤ colHeightBelow G u y := by
  unfold colHeightBelow
  have hr : r ∈ colRowsBelow G u y := mem_colRowsBelow.mpr ⟨hmem, hlt⟩
  rw [Finset.le_fold_max]
  exact Or.inr ⟨r, hr, le_rfl⟩

theorem colHeightBelow_nonneg {n : ℕ} (G : History n) (u : Fin n) (y : ℤ) :
    0 ≤ colHeightBelow G u y := by
  unfold colHeightBelow
  rw [Finset.le_fold_max]
  exact Or.inl (le_refl 0)

theorem colHeightBelow_lt_of_all_lt {n : ℕ} {G : History n} {u : Fin n} {y : ℤ}
    (hy : 0 < y) :
    colHeightBelow G u y < y := by
  unfold colHeightBelow
  rw [Finset.fold_max_lt]
  refine ⟨hy, ?_⟩
  intro r hr
  exact (mem_colRowsBelow.mp hr).2

theorem fold_max_zero_mem_of_pos {S : Finset ℤ} (hpos : 0 < S.fold max 0 id) :
    S.fold max 0 id ∈ S := by
  induction S using Finset.induction_on with
  | empty => simp at hpos
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha] at hpos ⊢
    dsimp at hpos ⊢
    rcases le_total a (s.fold max 0 id) with hle | hge
    · rw [max_eq_right hle] at hpos ⊢
      exact Finset.mem_insert_of_mem (ih hpos)
    · rw [max_eq_left hge]
      exact Finset.mem_insert_self a s

theorem colHeightBelow_mem_of_pos {n : ℕ} {G : History n} {u : Fin n} {y : ℤ}
    (hpos : 0 < colHeightBelow G u y) :
    (u, colHeightBelow G u y) ∈ G ∧ colHeightBelow G u y < y :=
  mem_colRowsBelow.mp (fold_max_zero_mem_of_pos hpos)

theorem colHeightBelow_lt_colHeightBelow_of_mem {n : ℕ} {G : History n}
    {u : Fin n} {r₁ r₂ : ℤ} (hmem₁ : (u, r₁) ∈ G) (hr₁_pos : 0 < r₁) (hlt : r₁ < r₂) :
    colHeightBelow G u r₁ < colHeightBelow G u r₂ := by
  have h1 : colHeightBelow G u r₁ < r₁ := colHeightBelow_lt_of_all_lt hr₁_pos
  have h2 : r₁ ≤ colHeightBelow G u r₂ := le_colHeightBelow_of_mem hmem₁ hlt
  exact lt_of_lt_of_le h1 h2

/-- The column predecessor map `pred_G(u, r) = (u, h_{<r}^G(u))` on a grid `G`. -/
def colPred {n : ℕ} (G : History n) (p : Point n) : Point n :=
  (p.1, colHeightBelow G p.1 p.2)

theorem colPred_injOn {n : ℕ} (G : History n) :
    Set.InjOn (colPred G) {p : Point n | p ∈ G ∧ 0 < p.2} := by
  rintro ⟨u₁, r₁⟩ ⟨hmem₁, hpos₁⟩ ⟨u₂, r₂⟩ ⟨hmem₂, hpos₂⟩ heq
  unfold colPred at heq
  injection heq with hu hr
  subst hu
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exfalso
    exact (ne_of_lt (colHeightBelow_lt_colHeightBelow_of_mem hmem₁ hpos₁ hlt)) hr
  · rfl
  · exfalso
    exact (ne_of_gt (colHeightBelow_lt_colHeightBelow_of_mem hmem₂ hpos₂ hgt)) hr

/-- The initial access column on row `p.2` for a point `p : Point n` (defaulting to `p.1` out of bounds). -/
def accessColAt {n : ℕ} (accesses : List (Fin n)) (p : Point n) : Fin n :=
  if h : (p.2 - 1).toNat < accesses.length then
    accesses[(p.2 - 1).toNat]'h
  else
    p.1

theorem accessColAt_eq_getElem {n : ℕ} (accesses : List (Fin n)) {p : Point n} {k : ℕ}
    (hk : k < accesses.length) (hp_row : p.2 = ((k + 1 : ℕ) : ℤ)) :
    accessColAt accesses p = accesses[k]'hk := by
  unfold accessColAt
  have hk_eq : (p.2 - 1).toNat = k := by omega
  have hlt : (p.2 - 1).toNat < accesses.length := by omega
  rw [dite_eq_left hlt]
  congr 1

end Snapshot

end DynamicallySuboptimal
