import DynamicallySuboptimal.Geometry.Greedy
import Mathlib.Data.Finset.Max

namespace DynamicallySuboptimal

/-- A point is a key-column together with an integer row. -/
abbrev Point (n : ℕ) := Fin n × ℤ

/-- The finite set of points strictly below the current sweep row. -/
abbrev History (n : ℕ) := Finset (Point n)

/-- All rows occurring in one key-column. -/
def columnRows {n : ℕ} (points : History n) (x : Fin n) : Finset ℤ :=
  (points.filter fun p => p.1 = x).image Prod.snd

/-- The canonical height profile of a finite point history. Empty columns
have height `⊥`. -/
def heightsOf {n : ℕ} (points : History n) : HeightState n :=
  fun x => (columnRows points x).max

/-- Every point in a sweep history occurs before row `t`. -/
def HistoryBelow {n : ℕ} (points : History n) (t : ℕ) : Prop :=
  ∀ p ∈ points, p.2 < (t : ℤ)

/-- `h` records exactly the greatest row occurring in every nonempty column
of `points`. The first clause is the upper-bound property and the second says
that every non-bottom height is attained by a point. -/
def Represents {n : ℕ} (points : History n) (h : HeightState n) : Prop :=
  (∀ p ∈ points, (p.2 : Height) ≤ h p.1) ∧
  (∀ x, h x ≠ ⊥ → ∃ y : ℤ, (x, y) ∈ points ∧ h x = (y : Height))

/-- The canonical `heightsOf` profile represents its source history. -/
theorem represents_heightsOf {n : ℕ} (points : History n) :
    Represents points (heightsOf points) := by
  constructor
  · intro p hp
    apply Finset.le_max
    simp only [columnRows, Finset.mem_image, Finset.mem_filter]
    exact ⟨p, ⟨hp, rfl⟩, rfl⟩
  · intro x hx
    obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.mp hx
    have hy_mem : y ∈ columnRows points x := by
      apply Finset.mem_of_max
      simpa [heightsOf] using hy.symm
    simp only [columnRows, Finset.mem_image, Finset.mem_filter] at hy_mem
    obtain ⟨p, ⟨hp, hpx⟩, hpy⟩ := hy_mem
    subst x
    subst y
    exact ⟨p.2, by simpa using hp, by simpa [heightsOf] using hy.symm⟩

/-- A represented history lying below `t` yields a fresh height profile. -/
theorem Represents.freshAt {n : ℕ} {points : History n} {h : HeightState n}
    {t : ℕ} (rep : Represents points h) (below : HistoryBelow points t) :
    FreshAt h t := by
  intro x
  by_cases hx : h x = ⊥
  · simp [hx, rowHeight]
  · obtain ⟨y, hy, hxy⟩ := rep.2 x hx
    rw [hxy]
    simp only [rowHeight, WithBot.coe_lt_coe]
    exact below (x, y) hy

/-- Membership in the oriented closed rectangle from old point `(x,bottom)`
to the fresh access point `(a,t)`. -/
def inSweepRectangle {n : ℕ} (t : ℕ) (a x : Fin n) (bottom : ℤ)
    (p : Point n) : Prop :=
  keyBetween a x p.1 ∧ bottom ≤ p.2 ∧ p.2 ≤ (t : ℤ)

/-- The old point `(x,bottom)` is in the history and is the only historical
point in its closed rectangle with the fresh access point `(a,t)`. -/
def historyRectangleEmpty {n : ℕ} (points : History n) (t : ℕ)
    (a x : Fin n) (bottom : ℤ) : Prop :=
  (x, bottom) ∈ points ∧ bottom < (t : ℤ) ∧
    ∀ p ∈ points, inSweepRectangle t a x bottom p → p = (x, bottom)

/-- Any empty-rectangle witness in a column is necessarily that column's
top point. Lower historical points can never be witnesses. -/
theorem empty_witness_is_top {n : ℕ} {points : History n} {h : HeightState n}
    {t : ℕ} {a x : Fin n} {bottom : ℤ}
    (rep : Represents points h) (below : HistoryBelow points t)
    (empty : historyRectangleEmpty points t a x bottom) :
    h x = (bottom : Height) := by
  have bottom_le : (bottom : Height) ≤ h x := rep.1 (x, bottom) empty.1
  have hx : h x ≠ ⊥ := by
    intro hbot
    rw [hbot] at bottom_le
    simp at bottom_le
  obtain ⟨top, htop_mem, htop⟩ := rep.2 x hx
  have bottom_le_top : bottom ≤ top := by
    rw [htop] at bottom_le
    exact_mod_cast bottom_le
  have top_le_t : top ≤ (t : ℤ) := (below (x, top) htop_mem).le
  have top_in_rectangle : inSweepRectangle t a x bottom (x, top) := by
    exact ⟨⟨min_le_right _ _, le_max_right _ _⟩, bottom_le_top, top_le_t⟩
  have point_eq := empty.2.2 (x, top) htop_mem top_in_rectangle
  have top_eq : top = bottom := congrArg Prod.snd point_eq
  simpa [top_eq] using htop

/-- For a represented pre-row history, existence of a genuinely empty
geometric rectangle is equivalent to being a strict outward height record. -/
theorem exists_historyRectangleEmpty_iff_recordVisible {n : ℕ}
    {points : History n} {h : HeightState n} {t : ℕ} {a x : Fin n}
    (rep : Represents points h) (below : HistoryBelow points t)
    (hxa : x ≠ a) :
    (∃ bottom : ℤ, historyRectangleEmpty points t a x bottom) ↔
      recordVisible h a x := by
  constructor
  · rintro ⟨bottom, empty⟩
    have htop : h x = (bottom : Height) :=
      empty_witness_is_top rep below empty
    refine ⟨hxa, ?_, ?_⟩
    · rw [htop]
      simp
    · intro z hbetween hzx
      by_contra hnot
      have hx_le_hz : h x ≤ h z := le_of_not_gt hnot
      have hz_ne : h z ≠ ⊥ := by
        intro hzbot
        rw [hzbot] at hx_le_hz
        have hx_ne : h x ≠ ⊥ := by simp [htop]
        exact hx_ne (bot_unique hx_le_hz)
      obtain ⟨row, hrow_mem, hrow⟩ := rep.2 z hz_ne
      have bottom_le_row : bottom ≤ row := by
        rw [htop, hrow] at hx_le_hz
        exact_mod_cast hx_le_hz
      have row_le_t : row ≤ (t : ℤ) := (below (z, row) hrow_mem).le
      have point_eq := empty.2.2 (z, row) hrow_mem
        ⟨hbetween, bottom_le_row, row_le_t⟩
      exact hzx (congrArg Prod.fst point_eq)
  · rintro ⟨_, hx, hrecord⟩
    obtain ⟨bottom, hbottom_mem, htop⟩ := rep.2 x hx
    refine ⟨bottom, hbottom_mem, below (x, bottom) hbottom_mem, ?_⟩
    rintro ⟨z, row⟩ hrow_mem hrect
    have zx : z = x := by
      by_contra hzx
      have hz_lt := hrecord z hrect.1 hzx
      have row_le_hz : (row : Height) ≤ h z :=
        rep.1 (z, row) hrow_mem
      have hx_le_row : h x ≤ (row : Height) := by
        rw [htop]
        exact_mod_cast hrect.2.1
      exact (not_lt_of_ge (le_trans hx_le_row row_le_hz)) hz_lt
    subst z
    have row_le_bottom : row ≤ bottom := by
      have row_le_top : (row : Height) ≤ h x := rep.1 (x, row) hrow_mem
      rw [htop] at row_le_top
      exact_mod_cast row_le_top
    have row_eq : row = bottom := le_antisymm row_le_bottom hrect.2.1
    simp [row_eq]

/-- The geometric rule over the complete finite point history. -/
def historyGeometricTouched {n : ℕ} (points : History n) (t : ℕ)
    (a x : Fin n) : Prop :=
  x = a ∨ (x ≠ a ∧ ∃ bottom : ℤ,
    historyRectangleEmpty points t a x bottom)

/-- The executable height-profile implementation agrees with the literal
empty-rectangle rule over every represented finite history. -/
theorem mem_touchSet_iff_historyGeometricTouched {n : ℕ}
    {points : History n} {h : HeightState n} {t : ℕ} {a x : Fin n}
    (rep : Represents points h) (below : HistoryBelow points t) :
    x ∈ touchSet h a ↔ historyGeometricTouched points t a x := by
  rw [mem_touchSet]
  constructor
  · rintro (rfl | hx)
    · exact Or.inl rfl
    · exact Or.inr ⟨hx.1,
        (exists_historyRectangleEmpty_iff_recordVisible rep below hx.1).2 hx⟩
  · rintro (rfl | ⟨hxa, hx⟩)
    · exact Or.inl rfl
    · exact Or.inr
        ((exists_historyRectangleEmpty_iff_recordVisible rep below hxa).1 hx)

/-- The points inserted by a simultaneous Greedy row. -/
def rowPoints {n : ℕ} (touched : Finset (Fin n)) (t : ℕ) : History n :=
  touched.image fun x => (x, (t : ℤ))

/-- Add one complete row as a batch. -/
def addRow {n : ℕ} (points : History n) (touched : Finset (Fin n))
    (t : ℕ) : History n :=
  points ∪ rowPoints touched t

/-- Batch insertion and the executable height update preserve the
history/profile representation relation. -/
theorem Represents.addRow_updateHeights {n : ℕ}
    {points : History n} {h : HeightState n} {touched : Finset (Fin n)} {t : ℕ}
    (rep : Represents points h) (fresh : FreshAt h t) :
    Represents (addRow points touched t) (updateHeights h touched t) := by
  constructor
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · by_cases hpx : p.1 ∈ touched
      · rw [updateHeights, ite_eq_left hpx]
        exact ((rep.1 p hp).trans_lt (fresh p.1)).le
      · simpa [updateHeights, hpx] using rep.1 p hp
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      simp [updateHeights, hx, rowHeight]
  · intro x hx
    by_cases hxt : x ∈ touched
    · refine ⟨(t : ℤ), ?_, ?_⟩
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x, hxt, rfl⟩)
      · simp [updateHeights, hxt, rowHeight]
    · have hx_old : h x ≠ ⊥ := by
        simpa [updateHeights, hxt] using hx
      obtain ⟨y, hy_mem, hy⟩ := rep.2 x hx_old
      refine ⟨y, Finset.mem_union_left _ hy_mem, ?_⟩
      simpa [updateHeights, hxt] using hy

/-- Adding row `t` to a history below `t` produces a history below `t+1`. -/
theorem addRow_historyBelow_succ {n : ℕ} {points : History n}
    {touched : Finset (Fin n)} {t : ℕ} (below : HistoryBelow points t) :
    HistoryBelow (addRow points touched t) (t + 1) := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · have := below p hp
    omega
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    omega

end DynamicallySuboptimal
