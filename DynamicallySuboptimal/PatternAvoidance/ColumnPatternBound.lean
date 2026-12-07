import DynamicallySuboptimal.PatternAvoidance.ColumnPatternSplit
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A rectangular bound for patterns with one entry per column

The induction splits columns into equal halves. Local rows retain the full
pattern avoidance premise. Global rows avoid the appropriate first- or
last-column deletion, with all pattern rows retained. No square-matrix
extremal bound is assumed.
-/

namespace DynamicallySuboptimal.Geometry

def columnDyadicWidth : ℕ → ℕ
  | 0 => 1
  | j + 1 => columnDyadicWidth j + columnDyadicWidth j

theorem columnDyadicWidth_eq_two_pow (j : ℕ) : columnDyadicWidth j = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [columnDyadicWidth, ih, pow_succ, Nat.mul_two]

/-- An explicit coefficient uniform over all maps from `a` pattern
columns into the fixed `h` pattern rows. -/
def columnPatternConstant (h a : ℕ) : ℕ := 2 ^ a * (h + 1)

theorem columnPatternConstant_pos (h a : ℕ) : 0 < columnPatternConstant h a := by
  exact Nat.mul_pos (pow_pos (by decide) _) (by omega)

theorem columnPatternConstant_succ (h a : ℕ) :
    columnPatternConstant h (a + 1) = 2 * columnPatternConstant h a := by
  simp only [columnPatternConstant, pow_succ]
  ring

private theorem pow_add_prev_le_succ_pow (n a : ℕ) :
    n ^ (a + 1) + n ^ a ≤ (n + 1) ^ (a + 1) := by
  calc
    _ = (n + 1) * n ^ a := by ring
    _ ≤ (n + 1) * (n + 1) ^ a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : n ≤ n + 1) a)
    _ = _ := by ring

/-- Dyadic rectangular bound, with an explicit coefficient and no
nonempty-row premise on the pattern. -/
theorem columnMatrixWeight_le_dyadic {α : Type*} [LinearOrder α] (h a : ℕ) :
    ∀ (j : ℕ) (p : Fin (a + 1) → Fin h) (R : Finset α)
      (M : α → Finset (Fin (columnDyadicWidth j))),
      AvoidsColumnPattern p R M →
        columnMatrixWeight R M ≤ columnPatternConstant h (a + 1) *
          (R.card + columnDyadicWidth j * (j + 1) ^ a) := by
  classical
  induction a with
  | zero =>
    intro j p R M havoid
    have hbase := columnMatrixWeight_le_of_avoids_single_column p R M havoid
    have hcoef : h - 1 ≤ columnPatternConstant h 1 := by
      simp only [columnPatternConstant, pow_one]
      omega
    simpa only [Nat.pow_zero, Nat.mul_one] using hbase.trans
      ((Nat.mul_le_mul_right (columnDyadicWidth j) hcoef).trans
        (Nat.mul_le_mul_left (columnPatternConstant h 1)
          (Nat.le_add_left (columnDyadicWidth j) R.card)))
  | succ a iha =>
    intro j
    induction j with
    | zero =>
      intro p R M _
      have hbase := columnMatrixWeight_le_rows_mul_columns R M
      have hcoef := columnPatternConstant_pos h (a + 1 + 1)
      simp only [columnDyadicWidth, Nat.mul_one] at hbase
      simp only [columnDyadicWidth, Nat.zero_add, one_pow, Nat.mul_one]
      nlinarith
    | succ j ihj =>
      intro p R M havoid
      let L := columnLocalLeft R M
      let Q := columnLocalRight R M
      let G := columnGlobalRows R M
      have hleft := avoidsColumnPattern_columnLeft havoid
      have hright := avoidsColumnPattern_columnRight havoid
      have hLL := ihj p L (columnLeft M)
        (avoidsColumnPattern_restrict_rows (Finset.filter_subset _ _) hleft)
      have hQR := ihj p Q (columnRight M)
        (avoidsColumnPattern_restrict_rows (Finset.filter_subset _ _) hright)
      have hGL := iha j (fun i => p i.castSucc) G (columnLeft M)
        (avoidsColumnPattern_dropLast_on_global p R M havoid)
      have hGR := iha j (fun i => p i.succ) G (columnRight M)
        (avoidsColumnPattern_dropFirst_on_global p R M havoid)
      have hcard : L.card + Q.card + G.card = R.card := column_row_partition_card R M
      have hcoef : columnPatternConstant h (a + 1 + 1) =
          2 * columnPatternConstant h (a + 1) := columnPatternConstant_succ h (a + 1)
      have hcoefle : columnPatternConstant h (a + 1) ≤
          columnPatternConstant h (a + 1 + 1) := by omega
      have hpoly := pow_add_prev_le_succ_pow (j + 1) a
      calc
        columnMatrixWeight R M = columnMatrixWeight L (columnLeft M) +
            columnMatrixWeight Q (columnRight M) + columnMatrixWeight G (columnLeft M) +
            columnMatrixWeight G (columnRight M) := columnMatrixWeight_partition R M
        _ ≤ columnPatternConstant h (a + 1 + 1) *
              (L.card + columnDyadicWidth j * (j + 1) ^ (a + 1)) +
            columnPatternConstant h (a + 1 + 1) *
              (Q.card + columnDyadicWidth j * (j + 1) ^ (a + 1)) +
            columnPatternConstant h (a + 1) *
              (G.card + columnDyadicWidth j * (j + 1) ^ a) +
            columnPatternConstant h (a + 1) *
              (G.card + columnDyadicWidth j * (j + 1) ^ a) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hLL hQR) hGL) hGR
        _ = columnPatternConstant h (a + 1 + 1) * (L.card + Q.card + G.card) +
            columnPatternConstant h (a + 1 + 1) *
              (columnDyadicWidth j + columnDyadicWidth j) * (j + 1) ^ (a + 1) +
            columnPatternConstant h (a + 1) *
              (columnDyadicWidth j + columnDyadicWidth j) * (j + 1) ^ a := by
          rw [hcoef]
          ring
        _ ≤ columnPatternConstant h (a + 1 + 1) * R.card +
            columnPatternConstant h (a + 1 + 1) *
              (columnDyadicWidth j + columnDyadicWidth j) * (j + 1) ^ (a + 1) +
            columnPatternConstant h (a + 1 + 1) *
              (columnDyadicWidth j + columnDyadicWidth j) * (j + 1) ^ a := by
          rw [hcard]
          exact Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoefle)) _
        _ = columnPatternConstant h (a + 1 + 1) *
            (R.card + (columnDyadicWidth j + columnDyadicWidth j) *
              ((j + 1) ^ (a + 1) + (j + 1) ^ a)) := by ring
        _ ≤ columnPatternConstant h (a + 1 + 1) *
            (R.card + (columnDyadicWidth j + columnDyadicWidth j) *
              (j + 1 + 1) ^ (a + 1)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left
            (Nat.mul_le_mul_left _ hpoly) _)
        _ = _ := rfl

/-- The rectangular coefficient after padding an arbitrary width to the
next power of two and replacing `log₂ c + 2` by `2(log₂ c + 1)`. -/
def columnPatternRectangularConstant (h a : ℕ) : ℕ :=
  2 ^ a * columnPatternConstant h a

/-- Every fixed pattern with one required entry per column has a
rectangular linear-plus-polylogarithmic bound. The coefficient of the row
count is independent of the host width. The explicit ambient row set
preserves empty pattern rows throughout the argument. -/
theorem columnMatrixWeight_le_linear_log {α : Type*} [LinearOrder α]
    (h a : ℕ) (p : Fin (a + 1) → Fin h) (R : Finset α)
    {c : ℕ} (M : α → Finset (Fin c)) (havoid : AvoidsColumnPattern p R M) :
    columnMatrixWeight R M ≤ columnPatternRectangularConstant h (a + 1) *
      (R.card + c * (Nat.log2 c + 1) ^ a) := by
  classical
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hzero := columnMatrixWeight_le_rows_mul_columns R M
    simp only [Nat.mul_zero] at hzero
    omega
  · let j := Nat.log2 c + 1
    have hpad : c ≤ columnDyadicWidth j := by
      rw [columnDyadicWidth_eq_two_pow]
      simpa only [j, Nat.log2_eq_log_two] using
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) c).le
    let f : Fin c ↪o Fin (columnDyadicWidth j) := Fin.castLEOrderEmb hpad
    let P := fun u => (M u).image f
    have hPavoid : AvoidsColumnPattern p R P := by
      intro hP
      exact havoid ((containsColumnPattern_image_iff p R M f).mp hP)
    have hP := columnMatrixWeight_le_dyadic h a j p R P hPavoid
    have hweight : columnMatrixWeight R P = columnMatrixWeight R M :=
      columnMatrixWeight_image R M f.toEmbedding
    rw [hweight] at hP
    have hwidth : columnDyadicWidth j ≤ 2 * c := by
      rw [columnDyadicWidth_eq_two_pow]
      dsimp only [j]
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (by
        simpa only [Nat.log2_eq_log_two] using Nat.pow_log_le_self 2 (Nat.ne_of_gt hc))
    have hlog : j + 1 ≤ 2 * (Nat.log2 c + 1) := by dsimp [j]; omega
    have hpoly : (j + 1) ^ a ≤ 2 ^ a * (Nat.log2 c + 1) ^ a := by
      simpa only [mul_pow] using Nat.pow_le_pow_left hlog a
    have herror : columnDyadicWidth j * (j + 1) ^ a ≤
        2 ^ (a + 1) * (c * (Nat.log2 c + 1) ^ a) := by
      calc
        _ ≤ (2 * c) * (2 ^ a * (Nat.log2 c + 1) ^ a) := Nat.mul_le_mul hwidth hpoly
        _ = _ := by rw [pow_succ]; ring
    have hfactor : 1 ≤ 2 ^ (a + 1) := Nat.succ_le_iff.mpr (pow_pos (by decide) _)
    calc
      columnMatrixWeight R M ≤ columnPatternConstant h (a + 1) *
          (R.card + columnDyadicWidth j * (j + 1) ^ a) := hP
      _ ≤ columnPatternConstant h (a + 1) *
          (R.card + 2 ^ (a + 1) * (c * (Nat.log2 c + 1) ^ a)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left herror _)
      _ ≤ columnPatternConstant h (a + 1) *
          (2 ^ (a + 1) * R.card + 2 ^ (a + 1) * (c * (Nat.log2 c + 1) ^ a)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (by simpa only [one_mul] using Nat.mul_le_mul_right R.card hfactor) _)
      _ = _ := by unfold columnPatternRectangularConstant; ring

/-- The same estimate indexed by the positive number of pattern columns. -/
theorem columnMatrixWeight_le_rectangular {α : Type*} [LinearOrder α]
    {h a c : ℕ} (ha : 0 < a) (p : Fin a → Fin h) (R : Finset α)
    (M : α → Finset (Fin c)) (havoid : AvoidsColumnPattern p R M) :
    columnMatrixWeight R M ≤ columnPatternRectangularConstant h a *
      (R.card + c * (Nat.log2 c + 1) ^ (a - 1)) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
    columnMatrixWeight_le_linear_log h b p R M havoid

end DynamicallySuboptimal.Geometry
