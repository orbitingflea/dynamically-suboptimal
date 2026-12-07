import DynamicallySuboptimal.PatternAvoidance.ColumnPattern

namespace DynamicallySuboptimal.Geometry

/-- Rows with no entry in the right half, including entirely empty rows. -/
def columnLocalLeft {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) : Finset α :=
  R.filter fun u => columnRight M u = ∅

/-- Rows with entries in the right half and none in the left half. -/
def columnLocalRight {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) : Finset α :=
  R.filter fun u => (columnRight M u).Nonempty ∧ columnLeft M u = ∅

/-- Rows with an entry in both halves. -/
def columnGlobalRows {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) : Finset α :=
  R.filter fun u => (columnLeft M u).Nonempty ∧ (columnRight M u).Nonempty

theorem card_columnLeft_add_card_columnRight {α : Type*} {c : ℕ}
    (M : α → Finset (Fin (c + c))) (u : α) :
    (columnLeft M u).card + (columnRight M u).card = (M u).card := by
  classical
  have heq : M u = (columnLeft M u).image (Fin.castAdd c) ∪
      (columnRight M u).image (Fin.natAdd c) := by
    ext x
    constructor
    · intro hx
      by_cases hxc : x.val < c
      · let y : Fin c := ⟨x.val, hxc⟩
        have hyx : Fin.castAdd c y = x := Fin.ext rfl
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨y, mem_columnLeft.mpr (hyx ▸ hx), hyx⟩
      · let y : Fin c := ⟨x.val - c, by have := x.isLt; omega⟩
        have hyx : Fin.natAdd c y = x := Fin.ext (by dsimp [y]; omega)
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨y, mem_columnRight.mpr (hyx ▸ hx), hyx⟩
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      all_goals obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      · exact mem_columnLeft.mp hy
      · exact mem_columnRight.mp hy
  have hdis : Disjoint ((columnLeft M u).image (Fin.castAdd c))
      ((columnRight M u).image (Fin.natAdd c)) := by
    apply Finset.disjoint_left.mpr
    intro x hxl hxr
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hxl
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hxr
    have hval := congrArg Fin.val (hy.trans hz.symm)
    have := y.isLt
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  rw [heq, Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (Fin.strictMono_castAdd c).injective,
    Finset.card_image_of_injective _ (Fin.strictMono_natAdd c).injective]

theorem columnMatrixWeight_split {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) :
    columnMatrixWeight R M = columnMatrixWeight R (columnLeft M) +
      columnMatrixWeight R (columnRight M) := by
  unfold columnMatrixWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  exact (card_columnLeft_add_card_columnRight M u).symm

theorem column_row_partition_card {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) :
    (columnLocalLeft R M).card + (columnLocalRight R M).card +
      (columnGlobalRows R M).card = R.card := by
  classical
  simp only [Finset.card_eq_sum_ones, columnLocalLeft, columnLocalRight,
    columnGlobalRows, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hr : columnRight M u = ∅
  · simp [hr]
  · have hrn := Finset.nonempty_iff_ne_empty.mpr hr
    by_cases hl : columnLeft M u = ∅
    · simp [hr, hrn, hl]
    · have hln := Finset.nonempty_iff_ne_empty.mpr hl
      simp [hr, hrn, hl, hln]

theorem columnMatrixWeight_partition {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) :
    columnMatrixWeight R M =
      columnMatrixWeight (columnLocalLeft R M) (columnLeft M) +
      columnMatrixWeight (columnLocalRight R M) (columnRight M) +
      columnMatrixWeight (columnGlobalRows R M) (columnLeft M) +
      columnMatrixWeight (columnGlobalRows R M) (columnRight M) := by
  classical
  rw [columnMatrixWeight_split]
  simp only [columnMatrixWeight, columnLocalLeft, columnLocalRight,
    columnGlobalRows, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hr : columnRight M u = ∅
  · simp [hr]
  · have hrn := Finset.nonempty_iff_ne_empty.mpr hr
    by_cases hl : columnLeft M u = ∅
    · simp [hr, hrn, hl]
    · have hln := Finset.nonempty_iff_ne_empty.mpr hl
      simp [hr, hrn, hl, hln]

private theorem strictMono_snoc {β : Type*} [LinearOrder β] {a : ℕ}
    {f : Fin a → β} {b : β} (hf : StrictMono f) (hb : ∀ i, f i < b) :
    StrictMono (Fin.snoc f b) := by
  intro i j hij
  have hijv : i.val < j.val := hij
  by_cases hj : j.val < a
  · have hi : i.val < a := by omega
    have hi' : i = (⟨i.val, hi⟩ : Fin a).castSucc := Fin.ext rfl
    have hj' : j = (⟨j.val, hj⟩ : Fin a).castSucc := Fin.ext rfl
    rw [hi', hj', Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hf (by simpa only [Fin.lt_def] using hij)
  · have haj : j.val = a := by have := j.isLt; omega
    have hj' : j = Fin.last a := Fin.ext (by simpa only [Fin.val_last] using haj)
    have hi : i.val < a := by omega
    have hi' : i = (⟨i.val, hi⟩ : Fin a).castSucc := Fin.ext rfl
    rw [hi', hj', Fin.snoc_castSucc, Fin.snoc_last]
    exact hb _

private theorem strictMono_cons {β : Type*} [LinearOrder β] {a : ℕ}
    {f : Fin a → β} {b : β} (hf : StrictMono f) (hb : ∀ i, b < f i) :
    StrictMono (Fin.cons b f) := by
  intro i j hij
  have hjpos : 0 < j.val := by omega
  let j' : Fin a := ⟨j.val - 1, by omega⟩
  have hj' : j = j'.succ := Fin.ext (by dsimp [j']; omega)
  by_cases hi : i.val = 0
  · have hi' : i = 0 := Fin.ext hi
    rw [hi', hj', Fin.cons_zero, Fin.cons_succ]
    exact hb _
  · let i' : Fin a := ⟨i.val - 1, by omega⟩
    have hi' : i = i'.succ := Fin.ext (by dsimp [i']; omega)
    rw [hi', hj', Fin.cons_succ, Fin.cons_succ]
    apply hf
    apply Fin.succ_lt_succ_iff.mp
    simpa only [← hi', ← hj'] using hij

/-- On rows meeting both halves, an occurrence with the last pattern
column removed could extend into the right half. All original pattern
rows, including empty ones, remain selected. -/
theorem avoidsColumnPattern_dropLast_on_global {α : Type*} [Preorder α]
    {h a c : ℕ} (p : Fin (a + 1) → Fin h) (R : Finset α)
    (M : α → Finset (Fin (c + c))) (havoid : AvoidsColumnPattern p R M) :
    AvoidsColumnPattern (fun i => p i.castSucc) (columnGlobalRows R M) (columnLeft M) := by
  classical
  rintro ⟨rows, cols, hr, hc, hrows, hmem⟩
  have hlast := (Finset.mem_filter.mp (hrows (p (Fin.last a)))).2.2
  obtain ⟨x, hx⟩ := hlast
  apply havoid
  refine ⟨rows, Fin.snoc (fun i => Fin.castAdd c (cols i)) (Fin.natAdd c x),
    hr, ?_, ?_, ?_⟩
  · apply strictMono_snoc ((Fin.strictMono_castAdd c).comp hc)
    intro i
    have := (cols i).isLt
    simp only [Function.comp_apply, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · intro i
    exact (Finset.mem_filter.mp (hrows i)).1
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [Fin.snoc_last] using mem_columnRight.mp hx
    · simpa only [Fin.snoc_castSucc] using mem_columnLeft.mp (hmem i)

/-- The reflected shortening uses an entry in the left half to restore
the first pattern column on its designated selected row. -/
theorem avoidsColumnPattern_dropFirst_on_global {α : Type*} [Preorder α]
    {h a c : ℕ} (p : Fin (a + 1) → Fin h) (R : Finset α)
    (M : α → Finset (Fin (c + c))) (havoid : AvoidsColumnPattern p R M) :
    AvoidsColumnPattern (fun i => p i.succ) (columnGlobalRows R M) (columnRight M) := by
  classical
  rintro ⟨rows, cols, hr, hc, hrows, hmem⟩
  have hfirst := (Finset.mem_filter.mp (hrows (p 0))).2.1
  obtain ⟨x, hx⟩ := hfirst
  apply havoid
  refine ⟨rows, Fin.cons (Fin.castAdd c x) (fun i => Fin.natAdd c (cols i)),
    hr, ?_, ?_, ?_⟩
  · apply strictMono_cons ((Fin.strictMono_natAdd c).comp hc)
    intro i
    have := x.isLt
    simp only [Function.comp_apply, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · intro i
    exact (Finset.mem_filter.mp (hrows i)).1
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.cons_zero] using mem_columnLeft.mp hx
    · simpa only [Fin.cons_succ] using mem_columnRight.mp (hmem i)

end DynamicallySuboptimal.Geometry
