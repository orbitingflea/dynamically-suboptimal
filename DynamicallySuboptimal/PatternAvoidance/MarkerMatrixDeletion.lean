import DynamicallySuboptimal.PatternAvoidance.ColumnPatternBound

/-!
# Marker column sets and matrix weight

Associates each virtual row with its occupied column labels and identifies
the resulting matrix weight with the cardinality of a simple marker set.
-/

namespace DynamicallySuboptimal.Geometry

/-- Column labels occupied on a given virtual row by a finite marker set. -/
def markerColumns {M R : Type*} [DecidableEq R] {c : ℕ}
    (T : Finset M) (row : M → R) (column : M → Fin c) (r : R) : Finset (Fin c) :=
  (T.filter fun m => row m = r).image column

/-- Simplicity identifies the marker count with matrix weight, using an
ambient row set containing every marker row. Empty ambient rows remain. -/
theorem columnMatrixWeight_markerColumns {M R : Type*}
    [DecidableEq R] {c : ℕ} (T : Finset M) (rows : Finset R)
    (row : M → R) (column : M → Fin c)
    (hinj : Function.Injective fun m => (column m, row m))
    (hrows : ∀ m ∈ T, row m ∈ rows) :
    columnMatrixWeight rows (markerColumns T row column) = T.card := by
  classical
  unfold columnMatrixWeight
  have hcard : ∀ r ∈ rows, (markerColumns T row column r).card =
      (T.filter fun m => row m = r).card := by
    intro r _
    apply Finset.card_image_iff.mpr
    intro m hm n hn hcol
    apply hinj
    exact Prod.ext hcol ((Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hn).2.symm)
  calc
    _ = ∑ r ∈ rows, (T.filter fun m => row m = r).card := Finset.sum_congr rfl hcard
    _ = T.card := (Finset.card_eq_sum_card_fiberwise hrows).symm

end DynamicallySuboptimal.Geometry
