import DynamicallySuboptimal.PatternAvoidance.ColumnPatternInflation
import DynamicallySuboptimal.PatternAvoidance.ColumnPatternMatrix
import DynamicallySuboptimal.PatternAvoidance.PermutationPattern

/-!
# Capture across half-open source-time slabs

Virtual rows may share a source-time band. A captured original lies
strictly after the outer band's end and no later than the inner band's
end. This half-open convention keeps captures in consecutive pattern
blocks strictly ordered even when their boundary time bands coincide.
-/

namespace DynamicallySuboptimal.Geometry

/-- A local pattern captures an original in its key-band bracket and
its half-open source-time slab. The host and original row types may be
different; `bandEnd` maps virtual rows to actual slab endpoints. -/
def ColumnPatternSlabCapture {α β γ V : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder V]
    {h a : ℕ} [NeZero h] [NeZero a]
    (Q : Fin a → Fin h) (keyBand : α → γ) (bandEnd : V → β)
    (S : Finset (γ × V)) (originals : Finset (α × β)) : Prop :=
  ∀ (rows : Fin h → V) (cols : Fin a → γ),
    StrictMono rows → StrictMono cols → (∀ j, (cols j, rows (Q j)) ∈ S) →
    ∃ p ∈ originals, cols ⊥ ≤ keyBand p.1 ∧ keyBand p.1 ≤ cols ⊤ ∧
      bandEnd (rows ⊥) < p.2 ∧ p.2 ≤ bandEnd (rows ⊤)

/-- Capturing each inflated block in its half-open slab captures the
outer permutation in the original points. Only monotonicity is needed
for key bands and source-time endpoints. -/
theorem containsPermutation_of_columnInflation_slabCapture
    {α β γ V : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder V]
    {k h a : ℕ} [NeZero h] [NeZero a]
    {π : Equiv.Perm (Fin k)} {Q : Fin a → Fin h}
    {keyBand : α → γ} {bandEnd : V → β}
    {S : Finset (γ × V)} {originals : Finset (α × β)}
    (hkey : Monotone keyBand) (hend : Monotone bandEnd)
    (hcap : ColumnPatternSlabCapture Q keyBand bandEnd S originals)
    (h : ContainsColumnPatternInSet (columnPatternInflation π Q) S) :
    ContainsPermutation π originals := by
  classical
  obtain ⟨rows, cols, hr, hc, hmem⟩ := h
  have hblocks (i : Fin k) : ∃ p ∈ originals,
      cols (finProdFinEquiv (π i, (⊥ : Fin a))) ≤ keyBand p.1 ∧
      keyBand p.1 ≤ cols (finProdFinEquiv (π i, (⊤ : Fin a))) ∧
      bandEnd (rows (finProdFinEquiv (i, (⊥ : Fin h)))) < p.2 ∧
      p.2 ≤ bandEnd (rows (finProdFinEquiv (i, (⊤ : Fin h)))) := by
    apply hcap (fun b => rows (finProdFinEquiv (i, b)))
      (fun b => cols (finProdFinEquiv (π i, b)))
      (hr.comp (columnPatternBlock_strictMono i))
      (hc.comp (columnPatternBlock_strictMono (π i)))
    intro b
    simpa only [columnPatternInflation_apply_pair] using hmem (finProdFinEquiv (π i, b))
  choose p hp hcl hcu hrl hru using hblocks
  refine ⟨fun i => (p i).2, fun j => (p (π.symm j)).1, ?_, ?_, ?_⟩
  · intro i j hij
    have hends := hend (hr (columnPatternBlock_separated hij ⊤ ⊥)).le
    exact lt_of_le_of_lt (hru i) (lt_of_le_of_lt hends (hrl j))
  · intro i j hij
    have hupper := hcu (π.symm i)
    have hlower := hcl (π.symm j)
    simp only [π.apply_symm_apply] at hupper hlower
    have hband : keyBand (p (π.symm i)).1 < keyBand (p (π.symm j)).1 :=
      lt_of_le_of_lt hupper (lt_of_lt_of_le
        (hc (columnPatternBlock_separated hij ⊤ ⊥)) hlower)
    apply lt_of_not_ge
    intro hrev
    exact (not_le_of_gt hband) (hkey hrev)
  · intro i
    simpa only [π.symm_apply_apply, Prod.eta] using hp i

theorem avoids_columnInflation_of_slabCapture
    {α β γ V : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder V]
    {k h a : ℕ} [NeZero h] [NeZero a]
    {π : Equiv.Perm (Fin k)} {Q : Fin a → Fin h}
    {keyBand : α → γ} {bandEnd : V → β}
    {S : Finset (γ × V)} {originals : Finset (α × β)}
    (hkey : Monotone keyBand) (hend : Monotone bandEnd)
    (hcap : ColumnPatternSlabCapture Q keyBand bandEnd S originals)
    (havoid : AvoidsPermutation π originals) :
    AvoidsColumnPatternInSet (columnPatternInflation π Q) S :=
  fun h => havoid (containsPermutation_of_columnInflation_slabCapture hkey hend hcap h)

end DynamicallySuboptimal.Geometry
