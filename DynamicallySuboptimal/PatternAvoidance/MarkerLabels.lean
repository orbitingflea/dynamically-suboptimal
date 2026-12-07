import DynamicallySuboptimal.PatternAvoidance.UniformGridBands
import DynamicallySuboptimal.PatternAvoidance.RepresentativeConflicts
import DynamicallySuboptimal.PatternAvoidance.ColumnPatternBound

/-!
# Labels for the seven-column marker pattern

Target labels use exact target bands. For raw labels we separate rays
within a child band from rays crossing a child band boundary.
-/

namespace DynamicallySuboptimal.Snapshot

open DynamicallySuboptimal.Geometry

/-- The raw-band rule separates rays that cross a child key boundary
from rays wholly inside a child key band. -/
inductive MarkerLabelRule where
  | target
  | rawSame
  | rawCross
  deriving DecidableEq

def markerLabelKey {n : ℕ} (X : List (Fin n)) (rule : MarkerLabelRule) (p : Point n) :
    Fin n :=
  match rule with
  | .target => p.1
  | .rawSame | .rawCross => accessColAt X p

/-- On parent band `K` this is the child band relative to its first
child band. Clipping gives a monotone map on the entire fine key order. -/
def localChildBand {n : ℕ} (D d K : ℕ) (hd : 0 < d) (x : Fin n) : Fin d :=
  ⟨min (d - 1) (uniformKeyBand D x - K * d), lt_of_le_of_lt (min_le_left ..) (by omega)⟩

theorem localChildBand_monotone {n : ℕ} (D d K : ℕ) (hd : 0 < d) :
    Monotone (@localChildBand n D d K hd) := by
  intro x y hxy
  exact min_le_min_left _ (Nat.sub_le_sub_right (uniformKeyBand_monotone D hxy) _)

theorem localChildBand_val {n : ℕ} {D d K : ℕ} (hd : 0 < d) {x : Fin n}
    (hx : uniformKeyBand (D * d) x = K) :
    (localChildBand D d K hd x).val = uniformKeyBand D x - K * d := by
  unfold uniformKeyBand at hx
  rw [← Nat.div_div_eq_div_mul] at hx
  obtain ⟨hlo, hhi⟩ := (Nat.div_eq_iff hd).mp hx
  change min (d - 1) (x.val / D - K * d) = _
  apply min_eq_right
  omega

theorem childBand_eq_of_localChildBand_eq {n : ℕ} {D d K : ℕ} (hd : 0 < d)
    {x y : Fin n} (hx : uniformKeyBand (D * d) x = K)
    (hy : uniformKeyBand (D * d) y = K)
    (h : localChildBand D d K hd x = localChildBand D d K hd y) :
    uniformKeyBand D x = uniformKeyBand D y := by
  have heq := congrArg Fin.val h
  rw [localChildBand_val hd hx, localChildBand_val hd hy] at heq
  unfold uniformKeyBand at hx hy
  rw [← Nat.div_div_eq_div_mul] at hx hy
  have hlo := ((Nat.div_eq_iff hd).mp hx).1
  have hlo' := ((Nat.div_eq_iff hd).mp hy).1
  unfold uniformKeyBand at heq ⊢
  omega

theorem rawBand_inj_of_crossing {n : ℕ} {X : List (Fin n)} {D : ℕ}
    {p q : Point n} (hp : uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1)
    (hq : uniformKeyBand D (accessColAt X q) < uniformKeyBand D q.1)
    (hdisj : RightRaysDisjoint X p q)
    (heq : uniformKeyBand D (accessColAt X p) = uniformKeyBand D (accessColAt X q)) :
    False := by
  rcases hdisj with h | h
  · exact (not_le_of_gt (heq ▸ hp)) (uniformKeyBand_monotone D h)
  · exact (not_le_of_gt (heq.symm ▸ hq)) (uniformKeyBand_monotone D h)

/-- The coefficient depends only on the forbidden permutation's size. -/
def markerPieceConstant (s : ℕ) : ℕ :=
  columnPatternRectangularConstant (s * 2) (s * 7) + 1

end DynamicallySuboptimal.Snapshot
