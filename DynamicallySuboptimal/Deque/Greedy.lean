import DynamicallySuboptimal.Deque.LifetimePhysicalSpan
import DynamicallySuboptimal.Deque.Operations
import DynamicallySuboptimal.Geometry.Accumulated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Simproc.FinsetInterval

/-! Ordinary geometric Greedy on physical deque updates. Each operation adds the raw
point and all active empty-rectangle corners simultaneously, on both sides of the raw key. -/

namespace DynamicallySuboptimal.Deque.Greedy

open Physical

variable {n : ℕ}

/-- Both vertical sides must survive throughout the rectangle. The empty-rectangle
test uses the history before the operation, including its nonpositive initial rows. -/
noncomputable def row (s : Finset (Fin n)) (ops : List (Operations.KeyedOp n))
    (i : ℕ) (G : History n) (a : Fin n) : Finset (Fin n) := by
  classical
  exact insert a (Finset.univ.filter fun x => ∃ d : ℤ,
    Survives s ops a d i ∧ Survives s ops x d i ∧ historyRectangleEmpty G (i+1) a x d)

theorem mem_row {s : Finset (Fin n)} {ops : List (Operations.KeyedOp n)} {i : ℕ}
    {G : History n} {a x : Fin n} :
    x ∈ row s ops i G a ↔ x = a ∨ ∃ d : ℤ,
      Survives s ops a d i ∧ Survives s ops x d i ∧ historyRectangleEmpty G (i+1) a x d := by
  classical
  simp [row]

/-- History through the first `i` updates. -/
noncomputable def past (s : Finset (Fin n)) (H : History n) (ops : List (Operations.KeyedOp n)) :
    ℕ → History n
  | 0 => H
  | i+1 =>
    let G := past s H ops i
    if hi : i < ops.length then addRow G (row s ops i G ops[i].2) (i+1) else G

noncomputable def touches (s : Finset (Fin n)) (H : History n) (ops : List (Operations.KeyedOp n))
    (i : Fin ops.length) := row s ops i (past s H ops i) ops[i].2

/-- One unit per distinct touched key per operation row. -/
noncomputable def cost (s : Finset (Fin n)) (H : History n) (ops : List (Operations.KeyedOp n)) :=
  ∑ i : Fin ops.length, (touches s H ops i).card

variable {s : Finset (Fin n)} {H : History n} {ops : List (Operations.KeyedOp n)}

theorem raw_mem (i : Fin ops.length) : ops[i].2 ∈ touches s H ops i :=
  mem_row.mpr (Or.inl rfl)

theorem live (i : Fin ops.length) : touches s H ops i ⊆ Physical.live (before s ops i) ops[i] := by
  intro x hx
  rcases mem_row.mp hx with rfl | ⟨d, _, surv, _⟩
  · exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (surv.2 i le_rfl surv.1)

theorem mem_past (k : ℕ) (p : Point n) :
    p ∈ past s H ops k ↔ p ∈ H ∨ ∃ i : Fin ops.length, i.val < k ∧
      p.1 ∈ touches s H ops i ∧ p.2 = (i.val : ℤ)+1 := by
  induction k with
  | zero => simp [past]
  | succ k ih =>
    rw [past]
    by_cases hk : k < ops.length
    · simp only [hk, ↓reduceDIte, mem_addRow, Nat.cast_add, Nat.cast_one, ih]
      constructor
      · rintro ((h | ⟨i,hi,hm,hr⟩) | ⟨hm, hr⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, hm, hr⟩
        · exact Or.inr ⟨⟨k,hk⟩, by simp, hm, hr⟩
      · rintro (h | ⟨i,hi,hm,hr⟩)
        · exact Or.inl (Or.inl h)
        · rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hlt | he
          · exact Or.inl (Or.inr ⟨i,hlt,hm,hr⟩)
          · have eq : i = ⟨k,hk⟩ := Fin.ext he
            subst i
            exact Or.inr ⟨hm, hr⟩
    · simp only [hk, ↓reduceDIte, ih]
      apply or_congr_right
      exact exists_congr fun i => and_congr_left fun _ => by have := i.isLt; omega

private theorem row_append (ys : List (Operations.KeyedOp n)) {i : ℕ} (hi : i ≤ ops.length)
    (G : History n) (a : Fin n) : row s (ops ++ ys) i G a = row s ops i G a := by
  have same (x : Fin n) (d : ℤ) :
      Survives s (ops ++ ys) x d i ↔ Survives s ops x d i := by
    unfold Survives
    apply and_congr_right
    intro _
    constructor <;> intro h k hk hr <;>
      simpa only [before, List.take_append_of_le_length (hk.trans hi)] using h k hk hr
  ext x
  simp only [mem_row, same]

theorem past_append (ys : List (Operations.KeyedOp n)) (i : ℕ) (hi : i ≤ ops.length) :
    past s H (ops ++ ys) i = past s H ops i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hk : i < ops.length := by omega
    have hk' : i < (ops ++ ys).length := by simp; omega
    simp only [past, hk, hk', ↓reduceDIte, ih hk.le, List.getElem_append_left hk, row_append ys hk.le]

theorem touches_append (ys : List (Operations.KeyedOp n)) (i : Fin ops.length) :
    touches s H (ops ++ ys) ⟨i, by simp; omega⟩ = touches s H ops i := by
  change row s (ops ++ ys) i _ (ops ++ ys)[i.val].2 = row s ops i _ ops[i.val].2
  rw [past_append ys i i.isLt.le, List.getElem_append_left i.isLt, row_append ys i.isLt.le]

theorem cost_le_append (ys : List (Operations.KeyedOp n)) : cost s H ops ≤ cost s H (ops ++ ys) := by
  unfold cost
  let e : Fin ops.length ↪ Fin (ops ++ ys).length :=
    ⟨fun i => ⟨i, by simp; omega⟩, fun _ _ h => Fin.ext (congrArg (fun j : Fin (ops ++ ys).length => j.val) h)⟩
  calc
    _ = ∑ j ∈ Finset.univ.map e, (touches s H (ops ++ ys) j).card := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ => congrArg Finset.card (touches_append ys i).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end DynamicallySuboptimal.Deque.Greedy
