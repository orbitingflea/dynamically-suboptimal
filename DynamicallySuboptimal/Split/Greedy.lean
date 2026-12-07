import DynamicallySuboptimal.Deque.TraceCounting
import DynamicallySuboptimal.Deque.LiftedDates
import DynamicallySuboptimal.Geometry.History

/-! Ordinary geometric Greedy for split trees. A previous pivot separates its two
open sides. Each split touches the Greedy records in the request's surviving interval
and removes the request from all future components. -/

namespace DynamicallySuboptimal.Split.Greedy

open Snapshot Deque

variable {n : ℕ}

/-- The live component of the requested key, expressed using the earlier split pivots. -/
def active (cut : Finset (Fin n)) (a : Fin n) :=
  Finset.univ.filter fun y => ∀ p ∈ cut, ¬ keyBetween a y p

def restrictedMarks (h : HeightState n) (cut : Finset (Fin n)) (a : Fin n) :=
  touchSet h a ∩ active cut a

def rows (h : HeightState n) (cut : Finset (Fin n)) (t : ℕ) : List (Fin n) → List (MarkedRow n)
  | [] => []
  | a :: xs =>
    let m := restrictedMarks h cut a
    ⟨a,m,∅⟩ :: rows (updateHeights h m t) (insert a cut) (t+1) xs

@[simp] theorem requests_rows (h : HeightState n) (cut : Finset (Fin n)) (t : ℕ) (xs : List (Fin n)) :
    (rows h cut t xs).map MarkedRow.request = xs := by
  induction xs generalizing h cut t with
  | nil => rfl
  | cons a xs ih => simp only [rows, List.map_cons, ih]

def cost (h : HeightState n) (xs : List (Fin n)) :=
  ((rows h ∅ 1 xs).map (fun r => r.marks.card)).sum

private theorem certifiedFrom {P : History n} {h : HeightState n} (cut : Finset (Fin n))
    (t : ℕ) (xs : List (Fin n)) (below : HistoryBelow P t)
    (clip : ∀ x, (colHeightBelow P x t : Height) = max (0 : Height) (h x)) :
    MarkedRow.Certified P t 0 (rows h cut t xs) := by
  induction xs generalizing P h cut t with
  | nil => trivial
  | cons a xs ih =>
    let m := restrictedMarks h cut a
    have record {x : Fin n} (hx : x ∈ m) (hn : x ≠ a) : recordVisible h a x :=
      (mem_touchSet.mp (Finset.mem_inter.mp hx).1).resolve_left hn
    refine ⟨?_, ?_, 0, by simp, ?_⟩
    · intro x hx hn y hy
      by_cases he : y = x
      · exact he ▸ le_rfl
      have le := (record hx hn).2.2 y hy he
      exact_mod_cast ((clip y).trans_le ((max_le_max_left (0 : Height) le.le).trans_eq (clip x).symm))
    · intro x hx hn hp _
      refine ⟨hn, hp, ?_⟩
      intro y hy he
      have strict := (record hx hn).2.2 y hy he
      have pos : (0 : Height) < (colHeightBelow P x t : Height) := by exact_mod_cast hp
      have lt : max (0 : Height) (h y) < max 0 (h x) := max_lt (pos.trans_eq (clip x))
        (strict.trans_le (le_max_right ..))
      exact_mod_cast ((clip y).trans_lt (lt.trans_eq (clip x).symm))
    · apply ih _ _ (addRow_historyBelow_succ below)
      intro x
      rw [colHeightBelow_add_visit below]
      simp only [updateHeights]
      split_ifs with hx
      · simp [rowHeight]
      · exact clip x

theorem rows_certified (h : HeightState n) (hf : FreshAt h 1) (xs : List (Fin n)) :
    MarkedRow.Certified ∅ 1 0 (rows h ∅ 1 xs) := by
  apply certifiedFrom _ _ _ (by simp [HistoryBelow])
  intro x
  have le : h x ≤ 0 := by
    have fresh := hf x
    cases e : h x using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe d =>
      rw [e] at fresh
      have lt : d < 1 := WithBot.coe_lt_coe.mp fresh
      exact_mod_cast (show d ≤ 0 by omega)
  simp [max_eq_left le, colHeightBelow, colRowsBelow]

end DynamicallySuboptimal.Split.Greedy
