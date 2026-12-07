import DynamicallySuboptimal.PatternAvoidance.SnapshotIntervalBundling
import DynamicallySuboptimal.PatternAvoidance.IntervalBundleCounting

/-! Dated-barrier charge in either orientation of a fixed representative snapshot. -/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

open DynamicallySuboptimal.Geometry

/-- An exact key has at most one outgoing representative whose source
is at or before the end of a slab and whose receipt is after that slab. -/
theorem outgoing_representative_eq_of_key_eq {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {p q : Point n}
    (hp : S.IsRepresentative p)
    (hq : S.IsRepresentative q) {hi : ℤ}
    (hps : S.previousDate p ≤ hi) (hqs : S.previousDate q ≤ hi)
    (hpt : hi < p.2) (hqt : hi < q.2) (hkey : p.1 = q.1) : p = q := by
  apply Prod.ext hkey
  rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
  · have hp' : (q.1, p.2) ∈ S.grid := by simpa only [← hkey] using hp.1
    have hle := le_colHeightBelow_of_mem hp' hlt
    change p.2 ≤ S.previousDate q at hle
    omega
  · exact heq
  · have hq' : (p.1, q.2) ∈ S.grid := by simpa only [hkey] using hq.1
    have hle := le_colHeightBelow_of_mem hq' hgt
    change q.2 ≤ S.previousDate p at hle
    omega

/-- Bracketing shared bundles force an actual contact in the earlier
child source slab. The no-original premise is exactly the empty parent
gap rectangle; it is not a cardinality or injectivity assumption. -/
theorem exists_touch_of_interior_shared_bundle {n : ℕ}
    {X : List (Fin n)} {S : RepresentativeSnapshot X} {W : ℕ} {E : Finset (Point n)}
    (B : IntervalBundling E (extendedRepresentativeLeft X W) extendedRepresentativeRight)
    {κ : Type*} (source : Point n → κ)
    (hdisjoint : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → source p = source q →
      extendedRepresentativeRight p ≤ extendedRepresentativeLeft X W q ∨
        extendedRepresentativeRight q ≤ extendedRepresentativeLeft X W p)
    {c₀ c₁ c₂ p₀ p₁ p₂ q₁ q₂ : Point n}
    (hp₀ : p₀ ∈ B.bundle c₀) (hp₁ : p₁ ∈ B.bundle c₁)
    (hp₂ : p₂ ∈ B.bundle c₂) (hq₁ : q₁ ∈ B.bundle c₁) (hq₂ : q₂ ∈ B.bundle c₂)
    (hc₀₁ : extendedRepresentativeRight c₀ < extendedRepresentativeRight c₁)
    (hc₁₂ : extendedRepresentativeRight c₁ < extendedRepresentativeRight c₂)
    (hsource₀₁ : source p₀ = source p₁) (hsource₁₂ : source q₁ = source q₂)
    (hrep₀ : S.IsRepresentative p₀)
    (hrep₂ : S.IsRepresentative p₂)
    (hrepq : S.IsRepresentative q₁)
    {lo hi : ℤ} (hlo : 0 < lo)
    (hp₀lo : lo ≤ S.previousDate p₀)
    (hp₂lo : lo ≤ S.previousDate p₂)
    (hp₀hi : S.previousDate p₀ ≤ hi)
    (hp₂hi : S.previousDate p₂ ≤ hi)
    (hqh : hi < S.previousDate q₁)
    (hempty : NoOriginalInSlab X hi (S.previousDate q₁) p₀.1 p₂.1) :
    ∃ v, lo ≤ v ∧ v ≤ hi ∧ (q₁.1, v) ∈ S.grid := by
  obtain ⟨hleft, hright⟩ := IntervalBundling.shared_bundle_bracket B source hdisjoint
    hp₀ hp₁ hp₂ hq₁ hq₂ hc₀₁ hc₁₂ hsource₀₁ hsource₁₂
  have hleft' : p₀.1 < q₁.1 := by
    change 2 * (p₀.1.val : ℤ) < 2 * (q₁.1.val : ℤ) at hleft
    have : (p₀.1.val : ℤ) < (q₁.1.val : ℤ) := by omega
    exact_mod_cast this
  have hright' : q₁.1 < p₂.1 := by
    change 2 * (q₁.1.val : ℤ) < 2 * (p₂.1.val : ℤ) at hright
    have : (q₁.1.val : ℤ) < (p₂.1.val : ℤ) := by omega
    exact_mod_cast this
  exact exists_touch_in_earlier_slab (S := S) hlo hleft' hright' hrep₀.source_mem hrep₂.source_mem
    hp₀lo hp₂lo hp₀hi hp₂hi hrepq.source_mem hqh hempty

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
