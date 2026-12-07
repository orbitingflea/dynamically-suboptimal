import DynamicallySuboptimal.Deque.LifetimeOrder
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import DynamicallySuboptimal.Geometry.Grid
import DynamicallySuboptimal.PatternAvoidance.PermutationPattern
import Mathlib.Tactic.Simproc.FinsetInterval

namespace DynamicallySuboptimal.Deque

def addresses (rs : List LifetimeRow) : Finset ℤ := (rs.map LifetimeRow.raw).toFinset

def coreAddress (rs : List LifetimeRow) (k : ℤ) : ℤ :=
  if 2*k ∈ addresses rs then 2*k else 2*k+1

theorem core_range (rs : List LifetimeRow) (k : ℤ) :
    2*k ≤ coreAddress rs k ∧ coreAddress rs k ≤ 2*k+1 := by
  unfold coreAddress
  split <;> omega

theorem core_strictMono (rs : List LifetimeRow) : StrictMono (coreAddress rs) := by
  intro a b hab
  have := core_range rs a
  have := core_range rs b
  omega

theorem raw_mem {rs : List LifetimeRow} {r : LifetimeRow} (hr : r ∈ rs) :
    r.raw ∈ addresses rs := List.mem_toFinset.mpr (List.mem_map_of_mem hr)

namespace Labeled

variable {s : Finset ℤ} {rs : List LifetimeRow}

theorem death_of_live (h : Labeled s rs) (i : ℕ) (hi : i < rs.length) {k : ℤ}
    (hk : k ∈ rs[i].live) : ∃ r ∈ rs, r.key = k ∧ r.op.isPush = false := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons r rs v ht ih =>
    cases i with
    | succ i =>
      obtain ⟨d, hd, hdk, hp⟩ := ih i (by simpa using hi) hk
      exact ⟨d, List.mem_cons_of_mem _ hd, hdk, hp⟩
    | zero =>
      change k ∈ r.live at hk
      by_cases hp : r.op.isPush = true
      · have hnext : k ∈ r.after := by simpa [LifetimeRow.after, hp, LifetimeRow.live] using hk
        obtain ⟨d, hd, hdk, hp⟩ := ht.death_from_start hnext
        exact ⟨d, List.mem_cons_of_mem _ hd, hdk, hp⟩
      · by_cases he : r.key = k
        · exact ⟨r, by simp, he, Bool.eq_false_iff.mpr hp⟩
        · have hnext : k ∈ r.after := by
            simpa [LifetimeRow.after, hp, LifetimeRow.live, Ne.symm he] using hk
          obtain ⟨d, hd, hdk, hp⟩ := ht.death_from_start hnext
          exact ⟨d, List.mem_cons_of_mem _ hd, hdk, hp⟩

theorem core_mem (h : Labeled s rs) (i : ℕ) (hi : i < rs.length) {k : ℤ}
    (hk : k ∈ rs[i].live) : coreAddress rs k ∈ addresses rs := by
  unfold coreAddress
  split
  · assumption
  · obtain ⟨r, hr, hkey, hp⟩ := h.death_of_live i hi hk
    simpa [LifetimeRow.raw, hkey, hp] using raw_mem hr

/-- Columns are precisely the used addresses in increasing order. -/
noncomputable def book (h : Labeled s rs) : Fin rs.length ≃o addresses rs :=
  (addresses rs).orderIsoOfFin (by simpa [addresses] using List.toFinset_card_of_nodup h.raw_nodup)

noncomputable def request (h : Labeled s rs) (i : Fin rs.length) : Fin rs.length :=
  h.book.symm ⟨rs[i].raw, raw_mem (List.getElem_mem _)⟩

noncomputable def accesses (h : Labeled s rs) : List (Fin rs.length) := List.ofFn h.request

@[simp] theorem length_accesses (h : Labeled s rs) : h.accesses.length = rs.length :=
  List.length_ofFn

@[simp] theorem getElem_accesses (h : Labeled s rs) (i : ℕ) (hi : i < h.accesses.length) :
    h.accesses[i] = h.request ⟨i, by simpa using hi⟩ := List.getElem_ofFn hi

@[simp] theorem book_request (h : Labeled s rs) (i : Fin rs.length) :
    (h.book (h.request i)).val = rs[i].raw := by simp [request]

theorem strictPermutation (h : Labeled s rs) : Snapshot.IsStrictPermutation h.accesses := by
  refine ⟨List.nodup_ofFn_ofInjective ?_, h.length_accesses⟩
  intro i j he
  have eq : rs[i].raw = rs[j].raw := by simpa using congrArg (fun x => (h.book x).val) he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (h.raw_injective i j hij j.isLt eq)
  · exact hij
  · exact False.elim (h.raw_injective j i hij i.isLt eq.symm)

end Labeled

/-- Row order 2, 4, 3, 1, 5 in one-based column notation. -/
def pattern24315 : Equiv.Perm (Fin 5) :=
  (Equiv.swap (0 : Fin 5) 1).trans (Equiv.swap (0 : Fin 5) 3)

theorem Labeled.avoids24315 {s : Finset ℤ} {rs : List LifetimeRow} (h : Labeled s rs) :
    Geometry.AvoidsPermutation pattern24315 (Snapshot.initialGrid h.accesses) := by
  rintro ⟨rows, cols, hrows, hcols, hmem⟩
  have each (a : Fin 5) : ∃ i : Fin rs.length,
      rows a = ((i.val+1 : ℕ) : ℤ) ∧ cols (pattern24315 a) = h.request i := by
    obtain ⟨i, hi, eq⟩ := Snapshot.mem_initialGrid_iff.mp (hmem a)
    exact ⟨⟨i, by simpa using hi⟩, congrArg Prod.snd eq,
      (congrArg Prod.fst eq).trans (h.getElem_accesses i hi)⟩
  choose t ht col using each
  have htime : StrictMono t := by
    intro a b hab
    have lt := hrows hab
    rw [ht, ht] at lt
    change (t a).val < (t b).val
    omega
  have comparable (a b : Fin 5) (hab : pattern24315 a < pattern24315 b) :
      rs[t a].raw < rs[t b].raw := by
    have lt := hcols hab
    rw [col, col] at lt
    have lt' := h.book.strictMono lt
    change (h.book _).val < (h.book _).val at lt'
    simpa using lt'
  exact h.excludesFive (t 0) (t 1) (t 2) (t 3) (t 4)
    (htime (by decide)) (htime (by decide)) (htime (by decide)) (htime (by decide))
    (comparable 3 0 (by decide)) (comparable 0 2 (by decide))
    (comparable 2 1 (by decide)) (comparable 1 4 (by decide))

end DynamicallySuboptimal.Deque
