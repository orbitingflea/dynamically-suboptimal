import DynamicallySuboptimal.PatternAvoidance.PatternLinearReflection
import DynamicallySuboptimal.PatternAvoidance.SnapshotCoarseProfile
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# From the Grid Step to the Two-Direction Profile Reduction

Combines rightward and reflected grid-step inequalities on a representative
snapshot into the two-direction multiscale profile step.
-/

namespace DynamicallySuboptimal.Snapshot

open DynamicallySuboptimal.Geometry Multiscale

/-- Rightward coarse-family contraction step for a fixed snapshot. -/
def SnapshotRightwardGridStep {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) (C a : ℕ) : Prop :=
  ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ bandCount X.length D → 2 ≤ k →
    ∀ E, S.IsCoarseRepresentativeFamily D false E →
      ∃ E' ⊆ E, S.IsCoarseRepresentativeFamily (D * d) false E' ∧
        (E.card : ℝ) ≤ (C : ℝ) *
          ((k : ℝ) * E'.card + (S.grid.card : ℝ) / k +
            (bandCount X.length D : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
            (bandCount X.length D : ℝ) * d / k)

private theorem rightwardProfile_le_step {n C a : ℕ}
    {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (hgrid : SnapshotRightwardGridStep S C a)
    {D d k : ℕ} (hD : 0 < D) (hd : 2 ≤ d) (hfactor : d ≤ bandCount X.length D)
    (hk : 2 ≤ k) :
    S.rightwardProfile D ≤ (C : ℝ) *
      ((k : ℝ) * S.rightwardProfile (D * d) + (S.grid.card : ℝ) / k +
        (bandCount X.length D : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
        (bandCount X.length D : ℝ) * d / k) := by
  obtain ⟨E, hE, hmax⟩ := S.exists_rightwardProfile_max hD
  obtain ⟨E', _, hE', hcard⟩ := hgrid D d k hD hd hfactor hk E hE
  rw [← hmax]
  apply hcard.trans
  have hmul := mul_le_mul_of_nonneg_left
    (RepresentativeSnapshot.card_family_le_rightwardProfile hE') (Nat.cast_nonneg k)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add hmul le_rfl) le_rfl) le_rfl) (Nat.cast_nonneg C)

/-- Applying the rightward grid step in both key orders bounds the
paired profile by the same expression, with twice the coefficient. -/
theorem RepresentativeSnapshot.twoDirectionProfile_le_step_of_snapshot {n C a : ℕ}
    {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (hgrid : SnapshotRightwardGridStep S C a)
    (hreflect : SnapshotRightwardGridStep S.reflect C a)
    {D d k : ℕ} (hD : 0 < D) (hd : 2 ≤ d) (hfactor : d ≤ bandCount X.length D)
    (hk : 2 ≤ k) :
    S.twoDirectionProfile D ≤ ((2 * C : ℕ) : ℝ) *
      ((k : ℝ) * S.twoDirectionProfile (D * d) + (S.grid.card : ℝ) / k +
        (bandCount X.length D : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
        (bandCount X.length D : ℝ) * d / k) := by
  have hs := rightwardProfile_le_step S hgrid hD hd hfactor hk
  have hr := rightwardProfile_le_step S.reflect hreflect hD hd
    (by simpa only [List.length_map] using hfactor) hk
  have hcard : S.reflect.grid.card = S.grid.card := card_reflectHistory S.grid
  rw [List.length_map, hcard] at hr
  let U : ℝ := (S.grid.card : ℝ) / k +
    (bandCount X.length D : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
      (bandCount X.length D : ℝ) * d / k
  let K := (k : ℝ) * S.twoDirectionProfile (D * d)
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (S.twoDirectionProfile_nonneg _)
  have hs' : S.rightwardProfile D ≤ (C : ℝ) *
      ((k : ℝ) * S.rightwardProfile (D * d) + U) := by
    convert hs using 1
    simp only [U]
    ring
  have hr' : S.reflect.rightwardProfile D ≤ (C : ℝ) *
      ((k : ℝ) * S.reflect.rightwardProfile (D * d) + U) := by
    convert hr using 1
    simp only [U]
    ring
  calc
    S.twoDirectionProfile D ≤ _ := add_le_add hs' hr'
    _ = C * (K + 2 * U) := by simp only [K, RepresentativeSnapshot.twoDirectionProfile]; ring
    _ ≤ C * (2 * (K + U)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hK]) (Nat.cast_nonneg C)
    _ = _ := by push_cast; simp only [K, U]; ring

/-- Avoiding a pattern of size at most one forces an empty access list. -/
theorem length_eq_zero_of_avoidsPermutation_of_size_le_one {n s : ℕ}
    {X : List (Fin n)} (π : Equiv.Perm (Fin s)) (hs : s ≤ 1)
    (havoid : AvoidsPermutation π (initialGrid X)) : X.length = 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · exact (havoid ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩).elim
  have hs1 : s = 1 := by omega
  subst s
  by_contra hlen
  have h0 : 0 < X.length := Nat.pos_of_ne_zero hlen
  have hpoint : (X[0]'h0, (1 : ℤ)) ∈ initialGrid X :=
    mem_initialGrid_iff.mpr ⟨0, h0, rfl⟩
  refine havoid ⟨fun _ => (1 : ℤ), fun _ => X[0]'h0, ?_, ?_, fun _ => hpoint⟩
  all_goals
    intro i j hij
    exact (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim

end DynamicallySuboptimal.Snapshot
