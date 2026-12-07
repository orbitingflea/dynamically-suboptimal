import DynamicallySuboptimal.BST.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Fintype.Basic

namespace DynamicallySuboptimal

/-- Seen from access key `a`, the previous top point in column `x` is a strict
outward record. The interval includes `a`, so an earlier point in column `a`
can block the rectangle. -/
def recordVisible {n : ℕ} (h : HeightState n) (a x : Fin n) : Prop :=
  x ≠ a ∧ h x ≠ ⊥ ∧
    ∀ z, keyBetween a x z → z ≠ x → h z < h x

instance instDecidableRecordVisible {n : ℕ} (h : HeightState n) (a x : Fin n) :
    Decidable (recordVisible h a x) := by
  unfold recordVisible
  infer_instance

/-- Greedy always touches the accessed key and touches exactly the strict
outward records on its two sides. All decisions use the pre-row snapshot. -/
def touchSet {n : ℕ} (h : HeightState n) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => x = a ∨ recordVisible h a x

@[simp]
theorem mem_touchSet {n : ℕ} {h : HeightState n} {a x : Fin n} :
    x ∈ touchSet h a ↔ x = a ∨ recordVisible h a x := by
  simp [touchSet]

/-- Batch-update the selected columns to the new row. -/
def updateHeights {n : ℕ} (h : HeightState n) (touched : Finset (Fin n))
    (t : ℕ) : HeightState n :=
  fun x => if x ∈ touched then rowHeight t else h x

structure StepResult (n : ℕ) where
  touched : Finset (Fin n)
  heights : HeightState n

/-- One deterministic Greedy row. Touches are computed first and then applied
simultaneously, so newly inserted row points cannot block later candidates. -/
def greedyStep {n : ℕ} (h : HeightState n) (a : Fin n) (t : ℕ) : StepResult n :=
  let touched := touchSet h a
  { touched := touched
    heights := updateHeights h touched t }

@[simp]
theorem greedyStep_touched {n : ℕ} (h : HeightState n) (a : Fin n) (t : ℕ) :
    (greedyStep h a t).touched = touchSet h a := by
  rfl

theorem rowHeight_lt_succ (t : ℕ) : rowHeight t < rowHeight (t + 1) := by
  simp only [rowHeight, WithBot.coe_lt_coe]
  omega

/-- A simultaneous update on row `t` leaves every column below row `t+1`. -/
theorem updateHeights_freshAt_succ {n : ℕ} {h : HeightState n}
    {t : ℕ} (touched : Finset (Fin n)) (fresh : FreshAt h t) :
    FreshAt (updateHeights h touched t) (t + 1) := by
  intro x
  simp only [updateHeights]
  split
  · exact rowHeight_lt_succ t
  · exact lt_trans (fresh x) (rowHeight_lt_succ t)

structure RunResult (n : ℕ) where
  trace : List (Finset (Fin n))
  heights : HeightState n

/-- Run Greedy from an arbitrary valid height profile and starting row. -/
def runFrom {n : ℕ} (h : HeightState n) (t : ℕ) :
    List (Fin n) → RunResult n
  | [] => { trace := [], heights := h }
  | a :: accesses =>
      let step := greedyStep h a t
      let tail := runFrom step.heights (t + 1) accesses
      { trace := step.touched :: tail.trace
        heights := tail.heights }

end DynamicallySuboptimal
