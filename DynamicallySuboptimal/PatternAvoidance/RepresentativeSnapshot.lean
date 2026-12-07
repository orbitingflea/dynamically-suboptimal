import DynamicallySuboptimal.PatternAvoidance.PatternLinearReflection
import DynamicallySuboptimal.PatternAvoidance.RepresentativeConflicts

/-!
# Snapshot Geometry for Representative Contraction

A representative snapshot is a finite grid on the access rows satisfying
weak previous-date visibility from each row's raw request.
-/

namespace DynamicallySuboptimal.Snapshot

structure RepresentativeSnapshot {n : ℕ} (X : List (Fin n)) where
  grid : History n
  row_bounds : ∀ p ∈ grid, 1 ≤ p.2 ∧ p.2 ≤ X.length
  weak_visibility : ∀ p ∈ grid, p.1 ≠ accessColAt X p →
    WeakPreviousRecord grid (accessColAt X p) p.1 p.2

namespace RepresentativeSnapshot

private theorem exists_accessRowIndex {n : ℕ} {X : List (Fin n)} {t : ℤ}
    (hlo : 1 ≤ t) (hhi : t ≤ X.length) :
    ∃ k : ℕ, k < X.length ∧ t = ((k + 1 : ℕ) : ℤ) := by
  refine ⟨(t - 1).toNat, ?_, ?_⟩ <;> omega

def reflect {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) :
    RepresentativeSnapshot (X.map Fin.rev) where
  grid := reflectHistory S.grid
  row_bounds := by
    intro p hp
    obtain ⟨q, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    simpa only [reflectPoint, List.length_map] using S.row_bounds q (mem_reflectHistory.mp hp)
  weak_visibility := by
    intro p hp hne
    obtain ⟨q, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
    rw [accessColAt_reflect] at hne ⊢
    exact (weakPreviousRecord_reflect_iff S.grid (accessColAt X q) q.1 q.2).mpr
      (S.weak_visibility q (mem_reflectHistory.mp hp) (fun heq => hne (congrArg Fin.rev heq)))

def previousDate {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) (p : Point n) : ℤ :=
  colHeightBelow S.grid p.1 p.2

def IsRepresentative {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (p : Point n) : Prop :=
  p ∈ S.grid ∧ p ∉ initialGrid X ∧ StrictPreviousRecord S.grid (accessColAt X p) p.1 p.2

noncomputable def representatives {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) :
    Finset (Point n) := by
  classical
  exact S.grid.filter S.IsRepresentative

@[simp] theorem mem_representatives {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {p : Point n} : p ∈ S.representatives ↔ S.IsRepresentative p := by
  classical
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨h.1, h⟩⟩

@[simp] theorem previousDate_reflect {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (p : Point n) : S.reflect.previousDate (reflectPoint p) = S.previousDate p :=
  colHeightBelow_reflect S.grid p.1 p.2

@[simp] theorem isRepresentative_reflect_iff {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) (p : Point n) :
    S.reflect.IsRepresentative (reflectPoint p) ↔ S.IsRepresentative p := by
  unfold IsRepresentative
  rw [initialGrid_reflect, accessColAt_reflect]
  exact and_congr mem_reflectHistory (and_congr mem_reflectHistory.not
    (strictPreviousRecord_reflect_iff S.grid (accessColAt X p) p.1 p.2))

@[simp] theorem representatives_reflect {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) :
    S.reflect.representatives = reflectHistory S.representatives := by
  ext p
  obtain ⟨q, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
  simp only [mem_reflectHistory, mem_representatives, isRepresentative_reflect_iff]

theorem IsRepresentative.source_mem {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {p : Point n} (hp : S.IsRepresentative p) :
    (p.1, S.previousDate p) ∈ S.grid :=
  (colHeightBelow_mem_of_pos hp.2.2.2.1).1

theorem IsRepresentative.source_lt_receipt {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {p : Point n} (hp : S.IsRepresentative p) :
    S.previousDate p < p.2 :=
  (colHeightBelow_mem_of_pos hp.2.2.2.1).2

/-- A later contact on the same column cannot precede the receipt. -/
theorem receipt_le_later_contact {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {p : Point n} {t : ℤ} (ht : (p.1, t) ∈ S.grid) (hprev : S.previousDate p < t) :
    p.2 ≤ t := by
  by_contra h
  have hle : t ≤ S.previousDate p := le_colHeightBelow_of_mem ht (lt_of_not_ge h)
  exact (not_le_of_gt hprev) hle

theorem originalAt_mem_initialGrid {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {p : Point n} (hp : p ∈ S.grid) :
    (accessColAt X p, p.2) ∈ initialGrid X := by
  obtain ⟨hlo, hhi⟩ := S.row_bounds p hp
  obtain ⟨k, hk, hrow⟩ := exists_accessRowIndex (X := X) hlo hhi
  rw [accessColAt_eq_getElem X hk hrow, hrow]
  exact mem_initialGrid_iff.mpr ⟨k, hk, rfl⟩

/-- The dated-barrier capture for either orientation of a snapshot. -/
theorem exists_touch_in_earlier_slab {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {a e x : Fin n} {lo hi ta te u : ℤ}
    (hlo : 0 < lo) (hax : a < x) (hxe : x < e)
    (ha : (a, ta) ∈ S.grid) (he : (e, te) ∈ S.grid)
    (hloa : lo ≤ ta) (hloe : lo ≤ te) (hahi : ta ≤ hi) (hehi : te ≤ hi)
    (hxu : (x, u) ∈ S.grid) (hhiu : hi < u)
    (hempty : NoOriginalInSlab X hi u a e) :
    ∃ v, lo ≤ v ∧ v ≤ hi ∧ (x, v) ∈ S.grid := by
  by_contra hnot
  have habsent : ∀ v, lo ≤ v → v ≤ hi → (x, v) ∉ S.grid :=
    fun v hvlo hvhi hv => hnot ⟨v, hvlo, hvhi, hv⟩
  have hraw : ∀ v, hi < v → v ≤ u →
      ¬ (a ≤ accessColAt X (x, v) ∧ accessColAt X (x, v) ≤ e) := by
    intro v hhiv hvu hkey
    have hvlo : 1 ≤ v := by omega
    have hvhi := hvu.trans (S.row_bounds (x, u) hxu).2
    obtain ⟨k, hk, hrow⟩ := exists_accessRowIndex (X := X) hvlo hvhi
    have hmem : (accessColAt X (x, v), v) ∈ initialGrid X := by
      rw [accessColAt_eq_getElem X hk hrow, hrow]
      exact mem_initialGrid_iff.mpr ⟨k, hk, rfl⟩
    apply hempty _ hmem hhiv hvu
    simpa only [keyBetween, min_eq_left (le_of_lt (lt_trans hax hxe)),
      max_eq_right (le_of_lt (lt_trans hax hxe))] using hkey
  have hvisible : ∀ p ∈ S.grid, p.1 ≠ accessColAt X (x, p.2) →
      WeakPreviousRecord S.grid (accessColAt X (x, p.2)) p.1 p.2 := by
    intro p hp hne
    obtain ⟨hl, hh⟩ := S.row_bounds p hp
    obtain ⟨k, hk, ht⟩ := exists_accessRowIndex (X := X) hl hh
    have hrawEq : accessColAt X p = accessColAt X (x, p.2) :=
      (accessColAt_eq_getElem X hk ht).trans
        (accessColAt_eq_getElem X hk (p := (x, p.2)) ht).symm
    rw [← hrawEq] at hne ⊢
    exact S.weak_visibility p hp hne
  exact not_mem_after_slab_of_dated_barriers (fun v => accessColAt X (x, v))
    hvisible hlo hax hxe ha he hloa hloe hahi hehi habsent hraw hhiu hxu

end RepresentativeSnapshot

end DynamicallySuboptimal.Snapshot
