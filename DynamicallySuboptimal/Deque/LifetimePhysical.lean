import DynamicallySuboptimal.Deque.LifetimeTrace
import Mathlib.Data.Finset.Sort

/-! Legality on a physical key universe. A deleted physical value may be inserted again. -/

namespace DynamicallySuboptimal.Deque.Physical

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

def live (s : Finset α) (o : Op × α) := insert o.2 s

def next (s : Finset α) (o : Op × α) := if o.1.isPush then insert o.2 s else s.erase o.2

structure Allowed (s : Finset α) (o : Op × α) : Prop where
  membership : o.2 ∈ s ↔ o.1.isPush = false
  min_le : o.1.isMin = true → ∀ z ∈ live s o, o.2 ≤ z
  le_max : o.1.isMin = false → ∀ z ∈ live s o, z ≤ o.2

/-- Physical endpoint updates, with a fresh insertion and a present deletion. -/
def Legal (s : Finset α) : List (Op × α) → Prop
  | [] => True
  | o :: ops => Allowed s o ∧ Legal (next s o) ops

def before (s : Finset α) (ops : List (Op × α)) (i : ℕ) : Finset α :=
  (ops.take i).foldl next s

@[simp] theorem before_zero (s : Finset α) (ops : List (Op × α)) : before s ops 0 = s := by
  simp [before]

@[simp] theorem before_cons_succ (s : Finset α) (o : Op × α) (ops : List (Op × α)) (i : ℕ) :
    before s (o::ops) (i+1) = before (next s o) ops i := rfl

theorem before_succ (s : Finset α) (ops : List (Op × α)) (i : ℕ) (hi : i < ops.length) :
    before s ops (i+1) = next (before s ops i) ops[i] := by
  induction ops generalizing s i with
  | nil => simp at hi
  | cons o ops ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ _ (by simpa using hi)

theorem Legal.allowed {s : Finset α} {ops : List (Op × α)} (h : Legal s ops)
    (i : ℕ) (hi : i < ops.length) : Allowed (before s ops i) ops[i] := by
  induction ops generalizing s i with
  | nil => simp at hi
  | cons o ops ih =>
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i (by simpa using hi)

theorem Allowed.card_next {s : Finset α} {o : Op × α} (h : Allowed s o) :
    (next s o).card = o.1.nextCount s.card := by
  cases hp : o.1.isPush with
  | false => simp [next, Op.nextCount, hp, Finset.card_erase_of_mem (h.membership.mpr hp)]
  | true =>
    have hn : o.2 ∉ s := fun he => by simpa [hp] using h.membership.mp he
    simp [next, Op.nextCount, hp, hn]

theorem Legal.shape {s : Finset α} {ops : List (Op × α)} (h : Legal s ops) :
    Deque.Legal s.card (ops.map Prod.fst) := by
  induction ops generalizing s with
  | nil => trivial
  | cons o ops ih =>
    refine ⟨?_, h.1.card_next ▸ ih h.2⟩
    cases hp : o.1.isPush with
    | true => exact Or.inl rfl
    | false => exact Or.inr (Finset.card_pos.mpr ⟨_, h.1.membership.mpr hp⟩)

theorem Legal.card_before {s : Finset α} {ops : List (Op × α)} (h : Legal s ops) (i : ℕ) :
    (before s ops i).card = finalCount s.card ((ops.take i).map Prod.fst) := by
  induction ops generalizing s i with
  | nil => simp [before, finalCount]
  | cons o ops ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [before_cons_succ, List.take_succ_cons, List.map_cons, finalCount]
      rw [← h.1.card_next]
      exact ih h.2 _

theorem legal_append {s : Finset α} {xs ys : List (Op × α)} :
    Legal s (xs ++ ys) ↔ Legal s xs ∧ Legal (xs.foldl next s) ys := by
  induction xs generalizing s with
  | nil => simp [Legal]
  | cons o xs ih => simp [Legal, ih, and_assoc]

private theorem drain_sorted (s : Finset α) :
    Legal s ((s.sort (· ≤ ·)).map fun k => (Op.popMin, k)) := by
  generalize hxs : s.sort (· ≤ ·) = xs
  have hset : s = xs.toFinset := by simp [← hxs]
  have sorted : xs.Pairwise (· < ·) := by
    rw [← hxs]
    exact s.sortedLT_sort.pairwise
  subst s
  clear hxs
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨hmin, hrest⟩ := List.pairwise_cons.mp sorted
    have hn : a ∉ xs := fun ha => (lt_irrefl a) (hmin a ha)
    refine ⟨⟨by simp [Op.isPush], ?_, by simp [Op.isMin]⟩, ?_⟩
    · intro _ z hz
      simp only [live, List.toFinset_cons, Finset.insert_idem, Finset.mem_insert,
        List.mem_toFinset] at hz
      exact hz.elim (fun he => he ▸ le_rfl) (fun hm => (hmin z hm).le)
    · simpa [next, Op.isPush, hn] using ih hrest

/-- Drain using the remaining actual values in increasing order. -/
def drain (s : Finset α) (ops : List (Op × α)) : List (Op × α) :=
  ops ++ ((ops.foldl next s).sort (· ≤ ·)).map fun k => (.popMin, k)

theorem Legal.drain {s : Finset α} {ops : List (Op × α)} (h : Legal s ops) :
    Legal s (Physical.drain s ops) := legal_append.mpr ⟨h, drain_sorted _⟩

theorem shape_drain {s : Finset α} {ops : List (Op × α)} (h : Legal s ops) :
    (drain s ops).map Prod.fst = Deque.drain s.card (ops.map Prod.fst) := by
  have hc := h.card_before ops.length
  simp [before] at hc
  simp [drain, Deque.drain, Function.comp_def, hc]

theorem of_labeled {s : Finset ℤ} {rs : List LifetimeRow} (h : Labeled s rs) :
    Legal s (rs.map fun r => (r.op, r.key)) := by
  induction h with
  | nil => trivial
  | cons v h ih => exact ⟨⟨v.membership, v.min_le, v.le_max⟩, ih⟩

theorem before_of_labeled {s : Finset ℤ} {rs : List LifetimeRow} (h : Labeled s rs)
    (i : ℕ) (hi : i < rs.length) : before s (rs.map fun r => (r.op,r.key)) i = rs[i].before := by
  induction h generalizing i with
  | nil => simp at hi
  | cons v h ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ (by simpa using hi)

/-- A finite physical trace gives an actual signed row history with exactly the same update word. -/
theorem Legal.exists_labeled_drain {s : Finset α} {ops : List (Op × α)} (h : Legal s ops) :
    ∃ u rs, Labeled u rs ∧ u.card = s.card ∧
      rs.map LifetimeRow.op = (Physical.drain s ops).map Prod.fst := by
  rw [shape_drain h]
  exact Deque.exists_labeled_drain h.shape

end DynamicallySuboptimal.Deque.Physical
