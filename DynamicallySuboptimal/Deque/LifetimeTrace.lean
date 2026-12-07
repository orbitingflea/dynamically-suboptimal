import DynamicallySuboptimal.Deque.LifetimeBasic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Basic

/-! Label lifetimes by the signed number of rows remaining at their deletion. -/

namespace DynamicallySuboptimal.Deque

structure LifetimeRow where
  op : Op
  key : ℤ
  before : Finset ℤ
  deriving DecidableEq, Inhabited

namespace LifetimeRow

def live (r : LifetimeRow) : Finset ℤ := insert r.key r.before

def after (r : LifetimeRow) : Finset ℤ :=
  if r.op.isPush then insert r.key r.before else r.before.erase r.key

/-- Two adjacent possible addresses per key, with the birth address first. -/
def raw (r : LifetimeRow) : ℤ := 2 * r.key + (if r.op.isPush then 0 else 1)

end LifetimeRow

def Fits (k : ℤ) (t : ℕ) : Prop := -(t : ℤ) ≤ k ∧ k ≤ t

theorem Fits.mono {k : ℤ} {s t : ℕ} (h : Fits k s) (hst : s ≤ t) : Fits k t := by
  unfold Fits at *
  omega

structure EndpointData (r : LifetimeRow) (t : ℕ) : Prop where
  membership : r.key ∈ r.before ↔ r.op.isPush = false
  min_le : r.op.isMin = true → ∀ z ∈ r.live, r.key ≤ z
  le_max : r.op.isMin = false → ∀ z ∈ r.live, z ≤ r.key
  bounds : ∀ z ∈ r.live, Fits z (t+1)
  deletion : r.op.isPush = false → r.key = if r.op.isMin then -((t+1 : ℕ) : ℤ) else ((t+1 : ℕ) : ℤ)

inductive Labeled : Finset ℤ → List LifetimeRow → Prop
  | nil : Labeled ∅ []
  | cons {r : LifetimeRow} {rs : List LifetimeRow} :
      EndpointData r rs.length → Labeled r.after rs → Labeled r.before (r :: rs)

namespace Labeled

theorem bounds {s : Finset ℤ} {rs : List LifetimeRow} (h : Labeled s rs) :
    ∀ k ∈ s, Fits k rs.length := by
  cases h with
  | nil => simp
  | cons v _ => exact fun k hk => v.bounds k (Finset.mem_insert_of_mem hk)

end Labeled

private def birth (op : Op) (k : ℤ) (s : Finset ℤ) : LifetimeRow := ⟨op, k, s.erase k⟩
private def death (op : Op) (k : ℤ) (s : Finset ℤ) : LifetimeRow := ⟨op, k, insert k s⟩

private theorem birthRow {s : Finset ℤ} {rs : List LifetimeRow} (hs : Labeled s rs)
    {op : Op} (hp : op.isPush = true) {k : ℤ} (hk : k ∈ s)
    (hl : op.isMin = true → ∀ z ∈ s, k ≤ z)
    (hr : op.isMin = false → ∀ z ∈ s, z ≤ k) :
    Labeled (s.erase k) (birth op k s :: rs) := by
  have hlive : (birth op k s).live = s := by simp [birth, LifetimeRow.live, hk]
  have ha : (birth op k s).after = s := by simp [birth, LifetimeRow.after, hp, hk]
  apply Labeled.cons (r := birth op k s) _ (ha.symm ▸ hs)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [birth, hp]
  · rw [hlive]; exact hl
  · rw [hlive]; exact hr
  · rw [hlive]
    exact fun z hz => (hs.bounds z hz).mono (by omega)
  · simp [birth, hp]

private theorem deathRow {s : Finset ℤ} {rs : List LifetimeRow} (hs : Labeled s rs)
    {op : Op} (hp : op.isPush = false)
    (k : ℤ) (hk : k = if op.isMin then -((rs.length+1 : ℕ) : ℤ) else ((rs.length+1 : ℕ) : ℤ)) :
    k ∉ s ∧ Labeled (insert k s) (death op k s :: rs) := by
  have hnot : ¬ Fits k rs.length := by
    unfold Fits
    split at hk <;> omega
  have fresh : k ∉ s := fun e => hnot (hs.bounds k e)
  have ha : (death op k s).after = s := by simp [death, LifetimeRow.after, hp, fresh]
  refine ⟨fresh, Labeled.cons (r := death op k s) ?_ (ha.symm ▸ hs)⟩
  have hlive : (death op k s).live = insert k s := by simp [death, LifetimeRow.live]
  refine ⟨by simp [death, hp], ?_, ?_, ?_, fun _ => hk⟩
  · change op.isMin = true → _
    intro hm z hz
    rw [hlive, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · rfl
    · have h := (hs.bounds z hz).1
      simp [hm] at hk
      change k ≤ z
      omega
  · change op.isMin = false → _
    intro hm z hz
    rw [hlive, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · rfl
    · have h := (hs.bounds z hz).2
      simp [hm] at hk
      change z ≤ k
      omega
  · intro z hz
    rw [hlive, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · unfold Fits
      split at hk <;> omega
    · exact (hs.bounds z hz).mono (by omega)

/-- Reconstruct the labels from the drained suffix, choosing a birth key at the named end. -/
theorem exists_labeled_of_finalCount_zero {n : ℕ} {ops : List Op}
    (h : Legal n ops) (he : finalCount n ops = 0) :
    ∃ s rs, Labeled s rs ∧ s.card = n ∧ rs.map LifetimeRow.op = ops := by
  induction ops generalizing n with
  | nil => exact ⟨∅, [], .nil, by simpa [finalCount] using he.symm, rfl⟩
  | cons op ops ih =>
    obtain ⟨hsize, htail⟩ := h
    obtain ⟨s, rs, hs, hc, hm⟩ := ih htail he
    by_cases hp : op.isPush = true
    · have hc' : s.card = n+1 := by simpa [Op.nextCount, hp] using hc
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      by_cases he' : op.isMin = true
      · let k := s.min' hne
        have hk : k ∈ s := s.min'_mem hne
        exact ⟨_, _, birthRow hs hp hk (fun _ => s.min'_le) (by simp [he']),
          by rw [Finset.card_erase_of_mem hk, hc']; omega, by simp [birth, hm]⟩
      · let k := s.max' hne
        have hk : k ∈ s := s.max'_mem hne
        exact ⟨_, _, birthRow hs hp hk (by simp [he']) (fun _ => s.le_max'),
          by rw [Finset.card_erase_of_mem hk, hc']; omega, by simp [birth, hm]⟩
    · have hp' : op.isPush = false := Bool.eq_false_iff.mpr hp
      have hc' : s.card = n-1 := by simpa [Op.nextCount, hp'] using hc
      have hn : 0 < n := hsize.resolve_left hp
      obtain ⟨fresh, ok⟩ := deathRow hs hp' _ rfl
      exact ⟨_, _, ok, by rw [Finset.card_insert_of_notMem fresh]; omega, by simp [death, hm]⟩

theorem exists_labeled_drain {n : ℕ} {ops : List Op} (h : Legal n ops) :
    ∃ s rs, Labeled s rs ∧ s.card = n ∧ rs.map LifetimeRow.op = drain n ops :=
  exists_labeled_of_finalCount_zero (legal_drain h) (finalCount_drain ..)

end DynamicallySuboptimal.Deque
