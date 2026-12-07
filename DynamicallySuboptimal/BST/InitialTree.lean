import DynamicallySuboptimal.BST.Tree
import DynamicallySuboptimal.Geometry.History
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Order.Lattice.Nat

namespace DynamicallySuboptimal.BST

/-! # Initial geometric history of a finite BST

Each key-column `x` is filled from the common floor `-maxDepth` up to its top
row `-depth x`, so `initialStack` encodes the initial tree's depth frontier on
nonpositive rows.
-/

namespace BSTree

variable {n : ℕ}

/-- Maximum key depth, with value zero for the empty key universe. -/
def maxDepth (tree : BSTree n) : ℕ :=
  Finset.univ.sup tree.depth

/-- The bottom row shared by every column of the initial history. -/
def commonFloor (tree : BSTree n) : ℤ :=
  -(tree.maxDepth : ℤ)

/-- The top row of a key-column in the initial history. -/
def topRow (tree : BSTree n) (key : Fin n) : ℤ :=
  -(tree.depth key : ℤ)

/-- Canonical initial height profile of a certified tree. -/
def initialHeights (tree : BSTree n) : HeightState n :=
  fun key => (tree.topRow key : Height)

/-- Computable integer interval using the concrete integer preorder.  The
explicit local instance avoids an unrelated noncomputable preorder instance
that mathlib can otherwise select for `ℤ`. -/
private def integerIcc (lower upper : ℤ) : Finset ℤ := by
  letI : Preorder ℤ := Int.instLinearOrder.toPreorder
  exact Finset.Icc lower upper

@[simp]
private theorem mem_integerIcc {lower upper row : ℤ} :
    row ∈ integerIcc lower upper ↔ lower ≤ row ∧ row ≤ upper := by
  unfold integerIcc
  let : Preorder ℤ := Int.instLinearOrder.toPreorder
  exact Finset.mem_Icc

/-- The complete common-floor stack encoding of a certified initial tree. -/
def initialStack (tree : BSTree n) : History n :=
  Finset.univ.biUnion fun key =>
    (integerIcc tree.commonFloor (tree.topRow key)).image fun row => (key, row)

/-- Every key depth is bounded by the computed maximum. -/
theorem depth_le_maxDepth (tree : BSTree n) (key : Fin n) :
    tree.depth key ≤ tree.maxDepth := by
  exact Finset.le_sup (Finset.mem_univ key)

/-- The common floor is weakly below every column top. -/
theorem commonFloor_le_topRow (tree : BSTree n) (key : Fin n) :
    tree.commonFloor ≤ tree.topRow key := by
  simp only [commonFloor, topRow, neg_le_neg_iff]
  exact_mod_cast tree.depth_le_maxDepth key

/-- Every column top is on or below row zero. -/
theorem topRow_nonpositive (tree : BSTree n) (key : Fin n) :
    tree.topRow key ≤ 0 := by
  simp [topRow]

/-- Exact point-membership characterization of the common-floor stack. -/
@[simp]
theorem mem_initialStack (tree : BSTree n) (point : Point n) :
    point ∈ tree.initialStack ↔
      tree.commonFloor ≤ point.2 ∧ point.2 ≤ tree.topRow point.1 := by
  simp only [initialStack, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, mem_integerIcc]
  constructor
  · rintro ⟨key, row, hrow, hpoint⟩
    cases hpoint
    exact hrow
  · intro hpoint
    exact ⟨point.1, point.2, hpoint, by simp⟩

/-- A row belongs to a stack column exactly when it lies between the common
floor and that column's depth frontier. -/
@[simp]
theorem mem_columnRows_initialStack (tree : BSTree n) (key : Fin n) (row : ℤ) :
    row ∈ columnRows tree.initialStack key ↔
      tree.commonFloor ≤ row ∧ row ≤ tree.topRow key := by
  simp [columnRows]

/-- The maximum row in every column is exactly its negative depth. -/
theorem heightsOf_initialStack (tree : BSTree n) :
    heightsOf tree.initialStack = tree.initialHeights := by
  funext key
  change (columnRows tree.initialStack key).max =
    (tree.topRow key : Height)
  apply le_antisymm
  · apply Finset.max_le
    intro row hrow
    have hle := (tree.mem_columnRows_initialStack key row).1 hrow |>.2
    simpa using hle
  · apply Finset.le_max
    exact (tree.mem_columnRows_initialStack key (tree.topRow key)).2
      ⟨tree.commonFloor_le_topRow key, le_rfl⟩

/-- The explicit depth frontier represents the full initial stack. -/
theorem represents_initialStack (tree : BSTree n) :
    Represents tree.initialStack tree.initialHeights := by
  rw [← tree.heightsOf_initialStack]
  exact represents_heightsOf tree.initialStack

/-- Every point in the initial stack lies on or below row zero. -/
theorem initialStack_row_nonpositive (tree : BSTree n) {point : Point n}
    (hpoint : point ∈ tree.initialStack) : point.2 ≤ 0 := by
  exact ((tree.mem_initialStack point).1 hpoint).2.trans
    (tree.topRow_nonpositive point.1)

/-- The entire initial stack precedes the first positive access row. -/
theorem initialStack_historyBelow_one (tree : BSTree n) :
    HistoryBelow tree.initialStack 1 := by
  intro point hpoint
  have hnonpositive := tree.initialStack_row_nonpositive hpoint
  omega

/-- The exact initial frontier is fresh for the first positive access row. -/
theorem initialHeights_freshAt_one (tree : BSTree n) :
    FreshAt tree.initialHeights 1 := by
  exact tree.represents_initialStack.freshAt tree.initialStack_historyBelow_one

end BSTree

end DynamicallySuboptimal.BST
