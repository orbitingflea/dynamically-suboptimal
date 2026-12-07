import DynamicallySuboptimal.Deque.LiftedDates
import DynamicallySuboptimal.Deque.LifetimeColumns
import DynamicallySuboptimal.Deque.SplayRun

/-! Encode a physical visited path using its request column and the first columns of other keys. -/

namespace DynamicallySuboptimal.Deque

open Splay

variable {n : ℕ}

namespace DateColumns

structure RowEncoding (c : DateColumns n) (r : LifetimeRow) where
  request : Fin n
  first : ℤ → Fin n
  request_address : c.address request = r.raw
  first_address : ∀ k ∈ r.live, c.address (first k) = c.core k
  birth_core : r.op.isPush = true → c.core r.key = r.raw

namespace RowEncoding

variable {c : DateColumns n} {r : LifetimeRow} (E : c.RowEncoding r)

/-- Replace the endpoint's first column by its operation column on this row. -/
def column (k : ℤ) : Fin n := if k = r.key then E.request else E.first k

@[simp] theorem column_endpoint : E.column r.key = E.request := by simp [column]

theorem address_of_ne {k : ℤ} (hk : k ∈ r.live) (hne : k ≠ r.key) :
    c.address (E.column k) = c.core k := by simpa [column, hne] using E.first_address k hk

theorem address_of_survivor {k : ℤ} (hk : k ∈ r.live)
    (hs : k ≠ r.key ∨ r.op.isPush = true) : c.address (E.column k) = c.core k := by
  by_cases he : k = r.key
  · subst k
    rw [E.column_endpoint, E.request_address, E.birth_core (hs.resolve_left (not_not_intro rfl))]
  · exact E.address_of_ne hk he

theorem request_key : c.address E.request / 2 = r.key := by
  rw [E.request_address]
  unfold LifetimeRow.raw
  split <;> omega

theorem decode {k : ℤ} (hk : k ∈ r.live) : c.address (E.column k) / 2 = k := by
  by_cases he : k = r.key
  · simpa [he] using E.request_key
  · rw [E.address_of_ne hk he, c.core_key]

theorem key_injective {k z : ℤ} (hk : k ∈ r.live) (hz : z ∈ r.live)
    (he : E.column k = E.column z) : k = z :=
  (E.decode hk).symm.trans ((congrArg (fun x => c.address x / 2) he).trans (E.decode hz))

/-- Encode every visit, also retaining the subset whose old eligibility flag is set. -/
def record (path : List (Entry ℤ)) : MarkedRow n where
  request := E.request
  marks := ((path.map Entry.key).map E.column).toFinset
  charged := (((path.filter Entry.eligible).map Entry.key).map E.column).toFinset

@[simp] theorem record_request (path : List (Entry ℤ)) : (E.record path).request = E.request := rfl

theorem mem_marks (path : List (Entry ℤ)) {x : Fin n} :
    x ∈ (E.record path).marks ↔ ∃ e ∈ path, E.column e.key = x := by
  simp [record]

theorem mem_charged (path : List (Entry ℤ)) {x : Fin n} :
    x ∈ (E.record path).charged ↔ ∃ e ∈ path, e.eligible = true ∧ E.column e.key = x := by
  simp only [record, List.mem_toFinset, List.mem_map, List.mem_filter]
  grind

theorem marks_card (path : List (Entry ℤ)) (hne : (path.map Entry.key).Nodup)
    (hlive : ∀ e ∈ path, e.key ∈ r.live) : (E.record path).marks.card = path.length := by
  have live (k : ℤ) (hk : k ∈ path.map Entry.key) : k ∈ r.live := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact hlive e he
  have hn := hne.map_on (f := E.column) (fun x hx y hy => E.key_injective (live x hx) (live y hy))
  simpa [record] using List.toFinset_card_of_nodup hn

theorem charged_card_le (path : List (Entry ℤ)) :
    (E.record path).charged.card ≤ pathFlags path := by
  rw [← length_filter_eligible]
  unfold record
  simpa using List.toFinset_card_le (((path.filter Entry.eligible).map Entry.key).map E.column)

theorem charged_of_eligible {path : List (Entry ℤ)} {e : Entry ℤ} (he : e ∈ path)
    (hp : e.eligible = true) : E.column e.key ∈ (E.record path).charged :=
  (E.mem_charged _).mpr ⟨e, he, hp, rfl⟩

/-- The positive mark on a surviving core is equivalent to an actual visit there. -/
theorem core_mem_marks_iff (path : List (Entry ℤ)) (hlive : ∀ e ∈ path, e.key ∈ r.live)
    {x : Fin n} {k : ℤ} (ha : c.address x = c.core k) (hne : k ≠ r.key) :
    x ∈ (E.record path).marks ↔ k ∈ path.map Entry.key := by
  rw [E.mem_marks]
  constructor
  · rintro ⟨e, he, rfl⟩
    have hk := E.decode (hlive _ he)
    rw [ha, c.core_key] at hk
    exact List.mem_map.mpr ⟨_, he, hk.symm⟩
  · rintro hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact ⟨_, he, c.ordered.injective ((E.address_of_ne (hlive _ he) hne).trans ha.symm)⟩

theorem marked_nonrequest {path : List (Entry ℤ)} {x : Fin n} (hx : x ∈ (E.record path).marks)
    (hne : x ≠ E.request) (hlive : ∀ e ∈ path, e.key ∈ r.live) :
    ∃ e ∈ path, e.key ≠ r.key ∧ c.address x = c.core e.key ∧ E.column e.key = x := by
  obtain ⟨e, he, rfl⟩ := (E.mem_marks _).mp hx
  have hk : e.key ≠ r.key := fun h => hne (h ▸ E.column_endpoint)
  exact ⟨_, he, hk, E.address_of_ne (hlive _ he) hk, rfl⟩

@[simp] theorem marks_singleton (e : Entry ℤ) :
    (E.record [e]).marks = {E.column e.key} := by simp [record]

@[simp] theorem charged_singleton_unflagged (e : Entry ℤ) (h : e.eligible = false) :
    (E.record [e]).charged = ∅ := by simp [record, h]

end RowEncoding
end DateColumns

namespace Labeled

variable {s : Finset ℤ} {rs : List LifetimeRow} (h : Labeled s rs)

noncomputable def dateColumns : DateColumns rs.length where
  address x := (h.book x).val
  ordered := fun _ _ lt => h.book.strictMono lt
  core := coreAddress rs
  core_bounds := core_range rs

noncomputable def rowEncoding (i : Fin rs.length) : h.dateColumns.RowEncoding rs[i] where
  request := h.request i
  first k := if hk : coreAddress rs k ∈ addresses rs then h.book.symm ⟨_, hk⟩ else h.request i
  request_address := h.book_request i
  first_address k hk := by
    have hm := h.core_mem i i.isLt hk
    simp [dateColumns, hm]
  birth_core hp := by
    have raw := raw_mem (r := rs[i]) (List.getElem_mem _)
    change rs[i.val].op.isPush = true at hp
    simp [LifetimeRow.raw, hp] at raw
    change coreAddress rs rs[i.val].key = rs[i.val].raw
    simp [LifetimeRow.raw, hp, coreAddress, raw]

@[simp] theorem rowEncoding_request (i : Fin rs.length) :
    (h.rowEncoding i).request = h.request i := rfl

end Labeled
end DynamicallySuboptimal.Deque
