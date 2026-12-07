import DynamicallySuboptimal.Geometry.Grid
import Mathlib.Data.Fintype.BigOperators

/-!
# Conflicts Between Previous-Date Representatives

Disjoint rightward rays and empty-slab predicates used in marker-conflict counting.
-/

namespace DynamicallySuboptimal.Snapshot

/-- Disjoint rightward rays `(raw(p), p.key]` and `(raw(q), q.key]`. The
formula is used only when both representatives lie right of their raws. -/
def RightRaysDisjoint {n : ℕ} (X : List (Fin n)) (p q : Point n) : Prop :=
  p.1 ≤ accessColAt X q ∨ q.1 ≤ accessColAt X p

/-- Two disjoint rightward rays ending at increasing keys force the raw
of the farther ray between the two target keys. -/
theorem raw_between_of_rightRaysDisjoint {n : ℕ} {X : List (Fin n)}
    {p q : Point n} (hp : accessColAt X p < p.1) (hq : accessColAt X q < q.1)
    (hpq : p.1 < q.1) (hdisj : RightRaysDisjoint X p q) :
    p.1 ≤ accessColAt X q ∧ accessColAt X q < q.1 := by
  refine ⟨?_, hq⟩
  rcases hdisj with h | h
  · exact h
  · exact (not_le_of_gt (lt_trans hp hpq) h).elim

/-- No original in the half-open time slab and closed key bracket. -/
def NoOriginalInSlab {n : ℕ} (X : List (Fin n)) (lo hi : ℤ) (a e : Fin n) : Prop :=
  ∀ p ∈ initialGrid X, lo < p.2 → p.2 ≤ hi → keyBetween a e p.1 → False

end DynamicallySuboptimal.Snapshot
