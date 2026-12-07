import DynamicallySuboptimal.PatternAvoidance.UniformGridBands
import DynamicallySuboptimal.PatternAvoidance.RepresentativeConflicts

/-!
# Extending representative rays across parent key bands

The extended rightward ray contains the first exact key of its target
parent band. Distinct target bands preserve disjointness when both rays
were disjoint before extension.
-/

namespace DynamicallySuboptimal.Snapshot

/-- Twice the ray's left endpoint, extended to half a key before its
parent band's first key. Integer coordinates avoid boundary exceptions
at the first key band. -/
def extendedRepresentativeLeft {n : ℕ} (X : List (Fin n)) (W : ℕ)
    (p : Point n) : ℤ :=
  min (2 * (accessColAt X p).val)
    (2 * ((uniformKeyBand W p.1 * W : ℕ) : ℤ) - 1)

def extendedRepresentativeRight {n : ℕ} (p : Point n) : ℤ := 2 * p.1.val

theorem extendedRepresentative_proper {n : ℕ} (X : List (Fin n)) (W : ℕ)
    (p : Point n) : extendedRepresentativeLeft X W p < extendedRepresentativeRight p := by
  have hband := Nat.div_mul_le_self p.1.val W
  have hband' : ((uniformKeyBand W p.1 * W : ℕ) : ℤ) ≤ p.1.val := by
    exact_mod_cast hband
  unfold extendedRepresentativeLeft extendedRepresentativeRight
  exact lt_of_le_of_lt (min_le_right _ _) (by omega)

theorem extendedRepresentative_contains_first {n : ℕ} (X : List (Fin n)) (W : ℕ)
    (p : Point n) :
    extendedRepresentativeLeft X W p < 2 * ((uniformKeyBand W p.1 * W : ℕ) : ℤ) ∧
      2 * ((uniformKeyBand W p.1 * W : ℕ) : ℤ) ≤ extendedRepresentativeRight p := by
  have hband := Nat.div_mul_le_self p.1.val W
  have hband' : ((uniformKeyBand W p.1 * W : ℕ) : ℤ) ≤ p.1.val := by
    exact_mod_cast hband
  unfold extendedRepresentativeLeft extendedRepresentativeRight
  exact ⟨lt_of_le_of_lt (min_le_right _ _) (by omega), by omega⟩

/-- Disjoint extended rays imply disjoint actual rays. -/
theorem rightRaysDisjoint_of_extended {n : ℕ} {X : List (Fin n)} {W : ℕ}
    {p q : Point n}
    (h : extendedRepresentativeRight p ≤ extendedRepresentativeLeft X W q ∨
      extendedRepresentativeRight q ≤ extendedRepresentativeLeft X W p) :
    RightRaysDisjoint X p q := by
  rcases h with h | h
  · left
    have h' := h.trans (min_le_left _ _)
    change 2 * (p.1.val : ℤ) ≤ 2 * ((accessColAt X q).val : ℤ) at h'
    have : (p.1.val : ℤ) ≤ (accessColAt X q).val := by omega
    exact_mod_cast this
  · right
    have h' := h.trans (min_le_left _ _)
    change 2 * (q.1.val : ℤ) ≤ 2 * ((accessColAt X p).val : ℤ) at h'
    have : (q.1.val : ℤ) ≤ (accessColAt X p).val := by omega
    exact_mod_cast this

/-- Distinct target parent bands preserve disjointness when two actual
rightward rays from one child vertex are extended leftward. -/
theorem extendedRepresentative_disjoint {n : ℕ} {X : List (Fin n)}
    {W : ℕ} (hW : 0 < W) {p q : Point n}
    (hp : accessColAt X p < p.1) (hq : accessColAt X q < q.1)
    (hdisj : RightRaysDisjoint X p q)
    (hband : uniformKeyBand W p.1 ≠ uniformKeyBand W q.1) :
    extendedRepresentativeRight p ≤ extendedRepresentativeLeft X W q ∨
      extendedRepresentativeRight q ≤ extendedRepresentativeLeft X W p := by
  have hforward : ∀ a b : Point n, accessColAt X b < b.1 →
      a.1 ≤ accessColAt X b → uniformKeyBand W a.1 ≠ uniformKeyBand W b.1 →
      extendedRepresentativeRight a ≤ extendedRepresentativeLeft X W b := by
    intro a b hb hab hne
    have habkey : a.1 < b.1 := lt_of_le_of_lt hab hb
    have hdivle := uniformKeyBand_monotone W habkey.le
    have hdivlt : a.1.val / W < b.1.val / W := lt_of_le_of_ne hdivle hne
    have hbefore : a.1.val < b.1.val / W * W :=
      (Nat.div_lt_iff_lt_mul hW).mp hdivlt
    have hbefore' : (a.1.val : ℤ) < ((uniformKeyBand W b.1 * W : ℕ) : ℤ) := by
      exact_mod_cast hbefore
    have hab' : (a.1.val : ℤ) ≤ (accessColAt X b).val := by exact_mod_cast hab
    unfold extendedRepresentativeLeft extendedRepresentativeRight
    exact le_min (by omega) (by omega)
  rcases hdisj with h | h
  · exact Or.inl (hforward p q hq h hband)
  · exact Or.inr (hforward q p hp h hband.symm)

end DynamicallySuboptimal.Snapshot
