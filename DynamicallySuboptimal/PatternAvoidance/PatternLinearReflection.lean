import DynamicallySuboptimal.PatternAvoidance.StrictGroups
import DynamicallySuboptimal.PatternAvoidance.PermutationPattern

/-!
# Horizontal Reflection of Snapshots and Pattern Avoidance

Reflecting keys preserves row dates, strict/weak previous-date records,
and complements permutation pattern column ranks.
-/

namespace DynamicallySuboptimal.Snapshot

open DynamicallySuboptimal.Geometry

theorem initialGrid_reflect {n : ℕ} (X : List (Fin n)) :
    initialGrid (X.map Fin.rev) = reflectHistory (initialGrid X) := by
  ext p
  obtain ⟨q, rfl⟩ := (Function.Involutive.surjective reflectPoint_reflectPoint) p
  rw [mem_reflectHistory, mem_initialGrid_iff, mem_initialGrid_iff]
  simp only [List.length_map, List.getElem_map]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, reflectPoint_injective n h⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

private theorem containsPermutation_reflect {n k : ℕ} {G : History n}
    {π : Equiv.Perm (Fin k)} (h : ContainsPermutation π G) :
    ContainsPermutation (π.trans Fin.revPerm) (reflectHistory G) := by
  obtain ⟨r, c, hr, hc, hmem⟩ := h
  refine ⟨r, fun i => (c i.rev).rev, hr, ?_, ?_⟩
  · intro i j hij
    exact Fin.rev_lt_rev.mpr (hc (Fin.rev_lt_rev.mpr hij))
  · intro i
    simpa [reflectPoint] using
      (mem_reflectHistory.mpr (hmem i) : reflectPoint (c (π i), r i) ∈ reflectHistory G)

/-- Reversing the key axis complements the permutation's column ranks. -/
theorem avoidsPermutation_reflectHistory_iff {n k : ℕ} (G : History n)
    (π : Equiv.Perm (Fin k)) :
    AvoidsPermutation (π.trans Fin.revPerm) (reflectHistory G) ↔ AvoidsPermutation π G := by
  constructor
  · intro h hp
    exact h (containsPermutation_reflect hp)
  · intro h hp
    have hπ : (π.trans Fin.revPerm).trans Fin.revPerm = π := by
      ext i
      simp
    exact h (by simpa only [hπ, reflectHistory_reflectHistory] using containsPermutation_reflect hp)

@[simp] theorem colHeightBelow_reflect {n : ℕ} (G : History n) (x : Fin n) (t : ℤ) :
    colHeightBelow (reflectHistory G) x.rev t = colHeightBelow G x t := by
  unfold colHeightBelow
  congr 1
  ext r
  rw [mem_colRowsBelow, mem_colRowsBelow]
  exact and_congr (mem_reflectHistory (p := (x, r))) Iff.rfl

@[simp] theorem accessColAt_reflect {n : ℕ} (X : List (Fin n)) (p : Point n) :
    accessColAt (X.map Fin.rev) (reflectPoint p) = (accessColAt X p).rev := by
  unfold accessColAt reflectPoint
  dsimp only
  by_cases h : (p.2 - 1).toNat < X.length
  · rw [dite_eq_left (by simpa using h), dite_eq_left h]
    simp
  · rw [dite_eq_right (by simpa using h), dite_eq_right h]

theorem strictPreviousRecord_reflect_iff {n : ℕ} (G : History n)
    (a x : Fin n) (t : ℤ) :
    StrictPreviousRecord (reflectHistory G) a.rev x.rev t ↔ StrictPreviousRecord G a x t := by
  simp only [StrictPreviousRecord, colHeightBelow_reflect]
  refine and_congr Fin.rev_injective.ne_iff (and_congr Iff.rfl ?_)
  constructor
  · intro h y hy hne
    simpa using h y.rev ((keyBetween_rev a x y).mpr hy) (by simpa using hne)
  · intro h y hy hne
    obtain ⟨z, rfl⟩ := Fin.rev_surjective y
    simpa using h z ((keyBetween_rev a x z).mp hy) (by simpa using hne)

theorem weakPreviousRecord_reflect_iff {n : ℕ} (G : History n) (a x : Fin n) (t : ℤ) :
    WeakPreviousRecord (reflectHistory G) a.rev x.rev t ↔ WeakPreviousRecord G a x t := by
  unfold WeakPreviousRecord
  constructor
  · intro h y hy
    simpa using h y.rev ((keyBetween_rev a x y).mpr hy)
  · intro h y hy
    obtain ⟨z, rfl⟩ := Fin.rev_surjective y
    simpa using h z ((keyBetween_rev a x z).mp hy)

end DynamicallySuboptimal.Snapshot
