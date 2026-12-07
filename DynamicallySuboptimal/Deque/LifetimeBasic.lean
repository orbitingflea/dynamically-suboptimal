import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

/-! The four comparison-based deque operations and the extension that deletes all survivors. -/

namespace DynamicallySuboptimal.Deque

inductive Op where
  | pushMin | pushMax | popMin | popMax
  deriving DecidableEq, Repr, Inhabited

namespace Op

def isPush : Op → Bool
  | pushMin | pushMax => true
  | popMin | popMax => false

def isMin : Op → Bool
  | pushMin | popMin => true
  | pushMax | popMax => false

/-- Number of keys after one operation. Legal traces never pop an empty deque. -/
def nextCount (op : Op) (n : ℕ) : ℕ := if op.isPush then n + 1 else n - 1

end Op

/-- Legality depends only on the number initially present and the requested ends. -/
def Legal (n : ℕ) : List Op → Prop
  | [] => True
  | op :: ops => (op.isPush = true ∨ 0 < n) ∧ Legal (op.nextCount n) ops

def finalCount (n : ℕ) : List Op → ℕ
  | [] => n
  | op :: ops => finalCount (op.nextCount n) ops

def pushCount (ops : List Op) : ℕ := ops.countP Op.isPush

def drain (n : ℕ) (ops : List Op) : List Op :=
  ops ++ List.replicate (finalCount n ops) .popMin

@[simp] theorem finalCount_append (n : ℕ) (xs ys : List Op) :
    finalCount n (xs ++ ys) = finalCount (finalCount n xs) ys := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem legal_append (n : ℕ) (xs ys : List Op) :
    Legal n (xs ++ ys) ↔ Legal n xs ∧ Legal (finalCount n xs) ys := by
  induction xs generalizing n with
  | nil => simp [Legal, finalCount]
  | cons x xs ih => simp [Legal, finalCount, ih, and_assoc]

private theorem replicate_popMin (n : ℕ) :
    Legal n (List.replicate n .popMin) ∧ finalCount n (List.replicate n .popMin) = 0 := by
  induction n with
  | zero => simp [Legal, finalCount]
  | succ n ih => simpa [List.replicate_succ, Legal, finalCount, Op.nextCount, Op.isPush] using ih

theorem legal_drain {n : ℕ} {xs : List Op} (h : Legal n xs) : Legal n (drain n xs) :=
  (legal_append ..).2 ⟨h, (replicate_popMin _).1⟩

@[simp] theorem finalCount_drain (n : ℕ) (xs : List Op) : finalCount n (drain n xs) = 0 := by
  unfold drain
  rw [finalCount_append]
  exact (replicate_popMin _).2

theorem length_add_finalCount {n : ℕ} {xs : List Op} (h : Legal n xs) :
    xs.length + finalCount n xs = n + 2 * pushCount xs := by
  induction xs generalizing n with
  | nil => simp [pushCount, finalCount]
  | cons x xs ih =>
    obtain ⟨hop, hs⟩ := h
    have e := ih hs
    cases x <;> simp [finalCount, Op.nextCount, Op.isPush, pushCount, List.countP_cons] at e hop ⊢ <;> omega

theorem length_drain {n : ℕ} {xs : List Op} (h : Legal n xs) :
    (drain n xs).length = n + 2 * pushCount xs := by
  simpa [drain] using length_add_finalCount h

end DynamicallySuboptimal.Deque
