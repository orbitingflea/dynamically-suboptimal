import DynamicallySuboptimal.PatternAvoidance.RepresentativeConflicts
import DynamicallySuboptimal.PatternAvoidance.ColumnPatternInflation

/-!
# Exact-key brackets from the seven marker labels

The target-band labeling rule orders exact keys immediately. For raw-band
labels, disjoint rightward rays put each target before the next raw on
the same pattern row. Both rules therefore yield the same strict inner
key pair and outer bracket. These lemmas do not assert that a marker
construction satisfies the input disjointness premises.
-/

namespace DynamicallySuboptimal.Snapshot

open DynamicallySuboptimal.Geometry

theorem lt_of_monotone_band_lt {n d : ℕ} {band : Fin n → Fin d}
    (hband : Monotone band) {x y : Fin n} (hxy : band x < band y) : x < y := by
  by_contra h
  exact (not_le_of_gt hxy) (hband (le_of_not_gt h))

/-- Ordered raws of disjoint rightward rays put the earlier target at
or before the later raw. Only nonemptiness of the later ray is needed. -/
theorem target_le_raw_of_ordered_raws {n : ℕ} {X : List (Fin n)} {p q : Point n}
    (hq : accessColAt X q < q.1)
    (hraw : accessColAt X p < accessColAt X q) (hdisj : RightRaysDisjoint X p q) :
    p.1 ≤ accessColAt X q := by
  rcases hdisj with h | h
  · exact h
  · exact ((not_le_of_gt (lt_trans hraw hq)) h).elim

/-- Target-band labels give the exact-key bracket directly. -/
theorem seven_target_labels_bracket {n d : ℕ} (p : Fin 7 → Point n)
    {band : Fin n → Fin d} (hband : Monotone band) (labels : Fin 7 → Fin d)
    (hlabels : StrictMono labels) (hlabel : ∀ i, labels i = band (p i).1) :
    (p 0).1 < (p 2).1 ∧ (p 2).1 < (p 3).1 ∧ (p 3).1 < (p 5).1 ∧
      labels 0 ≤ band (p 0).1 ∧ band (p 5).1 ≤ labels 6 := by
  have hkeys : StrictMono (fun i => (p i).1) := by
    intro i j hij
    apply lt_of_monotone_band_lt hband
    rw [← hlabel i, ← hlabel j]
    exact hlabels hij
  refine ⟨hkeys (by decide), hkeys (by decide), hkeys (by decide), ?_, ?_⟩
  · exact (hlabel 0).le
  · rw [← hlabel 5]
    exact (hlabels (by decide : (5 : Fin 7) < 6)).le

/-- Raw-band labels use the disjoint pairs `(0,1)`, `(2,3)`, `(3,4)`, and
`(5,6)` on their respective pattern rows. -/
theorem seven_raw_labels_bracket {n d : ℕ} (X : List (Fin n)) (p : Fin 7 → Point n)
    {band : Fin n → Fin d} (hband : Monotone band) (labels : Fin 7 → Fin d)
    (hlabels : StrictMono labels) (hlabel : ∀ i, labels i = band (accessColAt X (p i)))
    (hright : ∀ i, accessColAt X (p i) < (p i).1)
    (h01 : RightRaysDisjoint X (p 0) (p 1))
    (h23 : RightRaysDisjoint X (p 2) (p 3))
    (h34 : RightRaysDisjoint X (p 3) (p 4))
    (h56 : RightRaysDisjoint X (p 5) (p 6)) :
    (p 0).1 < (p 2).1 ∧ (p 2).1 < (p 3).1 ∧ (p 3).1 < (p 5).1 ∧
      labels 0 ≤ band (p 0).1 ∧ band (p 5).1 ≤ labels 6 := by
  have hraws : StrictMono (fun i => accessColAt X (p i)) := by
    intro i j hij
    apply lt_of_monotone_band_lt hband
    rw [← hlabel i, ← hlabel j]
    exact hlabels hij
  have hA := target_le_raw_of_ordered_raws (hright 1) (hraws (by decide)) h01
  have hB := target_le_raw_of_ordered_raws (hright 3) (hraws (by decide)) h23
  have hF := target_le_raw_of_ordered_raws (hright 4) (hraws (by decide)) h34
  have hE := target_le_raw_of_ordered_raws (hright 6) (hraws (by decide)) h56
  refine ⟨lt_of_le_of_lt hA (lt_trans (hraws (by decide)) (hright 2)),
    lt_of_le_of_lt hB (hright 3),
    lt_of_le_of_lt hF (lt_trans (hraws (by decide)) (hright 5)), ?_, ?_⟩
  · rw [hlabel 0]
    exact hband (hright 0).le
  · rw [hlabel 6]
    exact hband hE

/-- A uniform labeling rule for a seven-column occurrence yields the strict bracket `A < B < F < E`. -/
theorem seven_marker_bracket_of_labels {n d : ℕ} (X : List (Fin n))
    (p : Fin 7 → Point n) {band : Fin n → Fin d} (hband : Monotone band)
    (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = band (p i).1) ∨
      (∀ i, labels i = band (accessColAt X (p i))))
    (hright : ∀ i, accessColAt X (p i) < (p i).1)
    (hdisj : ∀ i j, sevenColumnPattern i = sevenColumnPattern j → i ≠ j →
      RightRaysDisjoint X (p i) (p j)) :
    (p 0).1 < (p 2).1 ∧ (p 2).1 < (p 3).1 ∧ (p 3).1 < (p 5).1 ∧
      labels 0 ≤ band (p 0).1 ∧ band (p 5).1 ≤ labels 6 := by
  rcases hlabel with hlabel | hlabel
  · exact seven_target_labels_bracket p hband labels hlabels hlabel
  · exact seven_raw_labels_bracket X p hband labels hlabels hlabel hright
      (hdisj 0 1 (by decide) (by decide)) (hdisj 2 3 (by decide) (by decide))
      (hdisj 3 4 (by decide) (by decide)) (hdisj 5 6 (by decide) (by decide))

/-- Every exact key in the outer bracket stays inside the seven label
bands, for either labeling rule. -/
theorem seven_marker_bracket_band_contains {n d : ℕ} (X : List (Fin n))
    (p : Fin 7 → Point n) {band : Fin n → Fin d} (hband : Monotone band)
    (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = band (p i).1) ∨
      (∀ i, labels i = band (accessColAt X (p i))))
    (hright : ∀ i, accessColAt X (p i) < (p i).1)
    (hdisj : ∀ i j, sevenColumnPattern i = sevenColumnPattern j → i ≠ j →
      RightRaysDisjoint X (p i) (p j)) {z : Fin n}
    (hz : keyBetween (p 0).1 (p 5).1 z) :
    labels 0 ≤ band z ∧ band z ≤ labels 6 := by
  obtain ⟨hAB, hBF, hFE, hlow, hhigh⟩ :=
    seven_marker_bracket_of_labels X p hband labels hlabels hlabel hright hdisj
  have hAE : (p 0).1 ≤ (p 5).1 := (lt_trans hAB (lt_trans hBF hFE)).le
  have hz' : (p 0).1 ≤ z ∧ z ≤ (p 5).1 := by
    simpa only [keyBetween, min_eq_left hAE, max_eq_right hAE] using hz
  exact ⟨hlow.trans (hband hz'.1), (hband hz'.2).trans hhigh⟩

end DynamicallySuboptimal.Snapshot
