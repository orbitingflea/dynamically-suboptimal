import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-!
# Binary patterns with one required entry per column

A pattern is a map from its columns to its rows. Repeated values are
allowed, and rows outside the map's range remain part of a containment
witness. In particular, restricting host rows never silently removes
empty pattern rows.
-/

namespace DynamicallySuboptimal.Geometry

/-- An `a`-column, `h`-row pattern occurs when all `h` rows can be selected
in order from the ambient row set, and each selected column has its
required entry. Additional host entries are allowed. -/
def ContainsColumnPattern {α : Type*} [Preorder α] {h a c : ℕ}
    (p : Fin a → Fin h) (R : Finset α) (M : α → Finset (Fin c)) : Prop :=
  ∃ (rows : Fin h → α) (cols : Fin a → Fin c),
    StrictMono rows ∧ StrictMono cols ∧ (∀ i, rows i ∈ R) ∧
      ∀ i, cols i ∈ M (rows (p i))

def AvoidsColumnPattern {α : Type*} [Preorder α] {h a c : ℕ}
    (p : Fin a → Fin h) (R : Finset α) (M : α → Finset (Fin c)) : Prop :=
  ¬ ContainsColumnPattern p R M

def columnMatrixWeight {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin c)) : ℕ :=
  ∑ u ∈ R, (M u).card

theorem containsColumnPattern_mono {α : Type*} [Preorder α] {h a c : ℕ}
    {p : Fin a → Fin h} {R T : Finset α} {M N : α → Finset (Fin c)}
    (hRT : R ⊆ T) (hMN : ∀ u ∈ R, M u ⊆ N u)
    (hp : ContainsColumnPattern p R M) : ContainsColumnPattern p T N := by
  obtain ⟨rows, cols, hr, hc, hrows, hmem⟩ := hp
  exact ⟨rows, cols, hr, hc, fun i => hRT (hrows i),
    fun i => hMN _ (hrows _) (hmem i)⟩

theorem avoidsColumnPattern_restrict_rows {α : Type*} [Preorder α] {h a c : ℕ}
    {p : Fin a → Fin h} {R T : Finset α} {M : α → Finset (Fin c)}
    (hTR : T ⊆ R) (hp : AvoidsColumnPattern p R M) :
    AvoidsColumnPattern p T M :=
  fun h => hp (containsColumnPattern_mono hTR (fun _ _ => Finset.Subset.refl _) h)

/-- Ordered column embeddings preserve and reflect containment. The
required entry in every pattern column supplies its preimage. -/
theorem containsColumnPattern_image_iff {α : Type*} [Preorder α]
    {h a c d : ℕ} (p : Fin a → Fin h) (R : Finset α)
    (M : α → Finset (Fin c)) (f : Fin c ↪o Fin d) :
    ContainsColumnPattern p R (fun u => (M u).image f) ↔
      ContainsColumnPattern p R M := by
  classical
  constructor
  · rintro ⟨rows, cols, hr, hc, hrows, hmem⟩
    choose col hcol hmap using fun i => Finset.mem_image.mp (hmem i)
    refine ⟨rows, col, hr, ?_, hrows, hcol⟩
    intro i j hij
    apply f.lt_iff_lt.mp
    rw [hmap, hmap]
    exact hc hij
  · rintro ⟨rows, cols, hr, hc, hrows, hmem⟩
    exact ⟨rows, f ∘ cols, hr, f.strictMono.comp hc, hrows,
      fun i => Finset.mem_image.mpr ⟨cols i, hmem i, rfl⟩⟩

theorem columnMatrixWeight_image {α : Type*} {c d : ℕ}
    (R : Finset α) (M : α → Finset (Fin c)) (f : Fin c ↪ Fin d) :
    columnMatrixWeight R (fun u => (M u).image f) = columnMatrixWeight R M := by
  classical
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.card_image_of_injective _ f.injective

theorem columnMatrixWeight_le_rows_mul_columns {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin c)) :
    columnMatrixWeight R M ≤ R.card * c := by
  classical
  calc
    _ ≤ ∑ _u ∈ R, c := Finset.sum_le_sum fun u _ => by
      simpa using Finset.card_le_univ (M u)
    _ = _ := by simp

/-- A one-column pattern can be placed on any sufficiently large set of
nonempty rows, even when the pattern has empty rows. -/
theorem nonempty_rows_lt_of_avoids_single_column {α : Type*} [LinearOrder α]
    {h c : ℕ} (p : Fin 1 → Fin h) (R : Finset α) (M : α → Finset (Fin c))
    (havoid : AvoidsColumnPattern p R M) :
    (R.filter fun u => (M u).Nonempty).card < h := by
  classical
  by_contra hnot
  obtain ⟨T, hTR, hT⟩ := Finset.exists_subset_card_eq (le_of_not_gt hnot)
  let rows := T.orderEmbOfFin hT
  have hrowT : ∀ i, rows i ∈ T := fun i => T.orderEmbOfFin_mem hT i
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hTR (hrowT (p 0)))).2
  apply havoid
  refine ⟨rows, fun _ => x, rows.strictMono, ?_, ?_, ?_⟩
  · intro i j hij
    have : i = j := Subsingleton.elim _ _
    exact (lt_irrefl i (this ▸ hij)).elim
  · intro i
    exact (Finset.mem_filter.mp (hTR (hrowT i))).1
  · intro i
    have : i = 0 := Subsingleton.elim _ _
    simpa only [this] using hx

theorem columnMatrixWeight_le_active_rows_mul_columns {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin c)) :
    columnMatrixWeight R M ≤ (R.filter fun u => (M u).Nonempty).card * c := by
  classical
  have heq : columnMatrixWeight R M =
      columnMatrixWeight (R.filter fun u => (M u).Nonempty) M := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u _ hu
    have hempty : M u = ∅ := by
      by_contra hne
      exact hu (Finset.mem_filter.mpr ⟨by assumption, Finset.nonempty_iff_ne_empty.mpr hne⟩)
    simp [hempty]
  rw [heq]
  exact columnMatrixWeight_le_rows_mul_columns _ _

/-- Base case of the rectangular bound. No restriction is imposed on the
number or placement of empty pattern rows. -/
theorem columnMatrixWeight_le_of_avoids_single_column {α : Type*} [LinearOrder α]
    {h c : ℕ} (p : Fin 1 → Fin h) (R : Finset α) (M : α → Finset (Fin c))
    (havoid : AvoidsColumnPattern p R M) :
    columnMatrixWeight R M ≤ (h - 1) * c := by
  have hactive := nonempty_rows_lt_of_avoids_single_column p R M havoid
  exact (columnMatrixWeight_le_active_rows_mul_columns R M).trans
    (Nat.mul_le_mul_right c (by omega))

/-- Left and right halves of a matrix with an even number of columns. -/
def columnLeft {α : Type*} {c : ℕ} (M : α → Finset (Fin (c + c)))
    (u : α) : Finset (Fin c) :=
  Finset.univ.filter fun x => Fin.castAdd c x ∈ M u

def columnRight {α : Type*} {c : ℕ} (M : α → Finset (Fin (c + c)))
    (u : α) : Finset (Fin c) :=
  Finset.univ.filter fun x => Fin.natAdd c x ∈ M u

@[simp] theorem mem_columnLeft {α : Type*} {c : ℕ}
    {M : α → Finset (Fin (c + c))} {u : α} {x : Fin c} :
    x ∈ columnLeft M u ↔ Fin.castAdd c x ∈ M u := by simp [columnLeft]

@[simp] theorem mem_columnRight {α : Type*} {c : ℕ}
    {M : α → Finset (Fin (c + c))} {u : α} {x : Fin c} :
    x ∈ columnRight M u ↔ Fin.natAdd c x ∈ M u := by simp [columnRight]

theorem avoidsColumnPattern_columnLeft {α : Type*} [Preorder α] {h a c : ℕ}
    {p : Fin a → Fin h} {R : Finset α} {M : α → Finset (Fin (c + c))}
    (havoid : AvoidsColumnPattern p R M) :
    AvoidsColumnPattern p R (columnLeft M) := by
  rintro ⟨rows, cols, hr, hc, hrows, hmem⟩
  apply havoid
  exact ⟨rows, Fin.castAdd c ∘ cols, hr, (Fin.strictMono_castAdd c).comp hc,
    hrows, fun i => mem_columnLeft.mp (hmem i)⟩

theorem avoidsColumnPattern_columnRight {α : Type*} [Preorder α] {h a c : ℕ}
    {p : Fin a → Fin h} {R : Finset α} {M : α → Finset (Fin (c + c))}
    (havoid : AvoidsColumnPattern p R M) :
    AvoidsColumnPattern p R (columnRight M) := by
  rintro ⟨rows, cols, hr, hc, hrows, hmem⟩
  apply havoid
  exact ⟨rows, Fin.natAdd c ∘ cols, hr, (Fin.strictMono_natAdd c).comp hc,
    hrows, fun i => mem_columnRight.mp (hmem i)⟩

end DynamicallySuboptimal.Geometry
