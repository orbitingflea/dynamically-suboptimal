import DynamicallySuboptimal.Geometry.Grid
import DynamicallySuboptimal.PatternAvoidance.CoarseGridGaps
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Uniform bands and their original occupancy

Keys and positive rows are divided into uniform bands. Coarsening by a
whole number of child bands preserves original occupancy by an image.
Source gaps and marker row identifiers use only these band coordinates.
-/

namespace DynamicallySuboptimal.Snapshot

def uniformKeyBand {n : ℕ} (D : ℕ) (x : Fin n) : ℕ := x.val / D

def uniformTimeBand (D : ℕ) (t : ℤ) : ℕ := (t - 1).toNat / D

def uniformOccupied {n : ℕ} (X : List (Fin n)) (D : ℕ) : Finset (ℕ × ℕ) :=
  (initialGrid X).image fun p => (uniformKeyBand D p.1, uniformTimeBand D p.2)

theorem uniformKeyBand_monotone {n : ℕ} (D : ℕ) : Monotone (@uniformKeyBand n D) := by
  intro x y hxy
  exact Nat.div_le_div_right hxy

theorem uniformTimeBand_monotone (D : ℕ) : Monotone (uniformTimeBand D) := by
  intro s t hst
  exact Nat.div_le_div_right (Int.toNat_le_toNat (by omega : s - 1 ≤ t - 1))

theorem uniformKeyBand_mul {n : ℕ} (D d : ℕ) (x : Fin n) :
    uniformKeyBand (D * d) x = uniformKeyBand D x / d := by
  simp only [uniformKeyBand, Nat.div_div_eq_div_mul]

theorem uniformTimeBand_mul (D d : ℕ) (t : ℤ) :
    uniformTimeBand (D * d) t = uniformTimeBand D t / d := by
  simp only [uniformTimeBand, Nat.div_div_eq_div_mul]

theorem uniformOccupied_mul {n : ℕ} (X : List (Fin n)) (D d : ℕ) :
    uniformOccupied X (D * d) =
      (uniformOccupied X D).image (fun q => (q.1 / d, q.2 / d)) := by
  simp only [uniformOccupied, Finset.image_image]
  congr 1
  funext p
  exact Prod.ext (uniformKeyBand_mul D d p.1) (uniformTimeBand_mul D d p.2)

abbrev MarkerVirtualRowId := ℕ ×ₗ (ℕ ×ₗ ℕ)

def markerRowTime (r : MarkerVirtualRowId) : ℕ := (ofLex r).1

def markerRowGap (r : MarkerVirtualRowId) : ℕ := (ofLex (ofLex r).2).1

def markerRowChunk (r : MarkerVirtualRowId) : ℕ := (ofLex (ofLex r).2).2

def uniformBandFirst (D u : ℕ) : ℤ := (u * D + 1 : ℕ)

def uniformBandLast (D u : ℕ) : ℤ := ((u + 1) * D : ℕ)

def markerGapRegion {n : ℕ} (X : List (Fin n)) (D : ℕ)
    (region : Finset (Fin n)) (u g : ℕ) : Finset (Fin n) :=
  region.filter fun x => (uniformKeyBand D x, u) ∉ uniformOccupied X D ∧
    gapIndex (uniformOccupied X D) u (uniformKeyBand D x) = g

theorem uniformTimeBand_bounds {D u : ℕ} (hD : 0 < D) {t : ℤ} (ht : 0 < t)
    (hu : uniformTimeBand D t = u) : uniformBandFirst D u ≤ t ∧ t ≤ uniformBandLast D u := by
  have hdiv := (Nat.div_eq_iff hD).mp hu
  dsimp [uniformBandFirst, uniformBandLast]
  have hsum : 1 ≤ u * D + D := by omega
  zify [hsum] at hdiv
  have htNat : ((t - 1).toNat : ℤ) = t - 1 := by omega
  constructor <;> nlinarith

theorem uniformBandLast_lt_first {D u v : ℕ} (_hD : 0 < D) (huv : u < v) :
    uniformBandLast D u < uniformBandFirst D v := by
  have hmul : (u + 1) * D ≤ v * D := Nat.mul_le_mul_right D huv
  dsimp [uniformBandLast, uniformBandFirst]
  exact_mod_cast Nat.lt_succ_of_le hmul

theorem markerGapRegion_convex {n : ℕ} (X : List (Fin n)) (D : ℕ)
    {region : Finset (Fin n)}
    (hregion : ∀ a ∈ region, ∀ e ∈ region, ∀ x, keyBetween a e x → x ∈ region)
    (u g : ℕ) :
    ∀ a ∈ markerGapRegion X D region u g, ∀ e ∈ markerGapRegion X D region u g,
      ∀ x, keyBetween a e x → x ∈ markerGapRegion X D region u g := by
  intro a ha e he x hax
  obtain ⟨haR, haempty, hag⟩ := Finset.mem_filter.mp ha
  obtain ⟨heR, heempty, heg⟩ := Finset.mem_filter.mp he
  have hgap : SameEmptyGap (uniformOccupied X D) u (uniformKeyBand D a) (uniformKeyBand D e) :=
    ⟨haempty, heempty, hag.trans heg.symm⟩
  have hbetween : min (uniformKeyBand D a) (uniformKeyBand D e) ≤ uniformKeyBand D x ∧
      uniformKeyBand D x ≤ max (uniformKeyBand D a) (uniformKeyBand D e) := by
    have hlo := hax.1
    have hhi := hax.2
    simp only [min_le_iff, le_max_iff] at hlo hhi ⊢
    exact ⟨hlo.imp (fun h => Nat.div_le_div_right h) (fun h => Nat.div_le_div_right h),
      hhi.imp (fun h => Nat.div_le_div_right h) (fun h => Nat.div_le_div_right h)⟩
  have hxgap := hgap.of_between hbetween
  exact Finset.mem_filter.mpr ⟨hregion a haR e heR x hax, hxgap.2.1, hxgap.2.2.symm.trans hag⟩

/-- The positive row interval is exactly its uniform time band. -/
theorem uniformTimeBand_eq_of_bounds {D u : ℕ} (hD : 0 < D) {t : ℤ}
    (hlo : uniformBandFirst D u ≤ t) (hhi : t ≤ uniformBandLast D u) :
    uniformTimeBand D t = u := by
  have hfirst : 0 < uniformBandFirst D u := by dsimp [uniformBandFirst]; positivity
  have ht : 0 < t := lt_of_lt_of_le hfirst hlo
  have htNat : ((t - 1).toNat : ℤ) = t - 1 := by omega
  unfold uniformTimeBand
  apply (Nat.div_eq_iff hD).mpr
  have hsum : 1 ≤ u * D + D := by omega
  dsimp [uniformBandFirst, uniformBandLast] at hlo hhi
  zify [hsum]
  constructor <;> nlinarith

/-- Space-time boxes for different source vertices are disjoint. -/
theorem markerGapBox_vertex_unique {n : ℕ} {X : List (Fin n)} {D : ℕ}
    (hD : 0 < D) {region region' : Finset (Fin n)} {u g v h : ℕ} {x : Fin n} {t : ℤ}
    (hxu : x ∈ markerGapRegion X D region u g)
    (hxv : x ∈ markerGapRegion X D region' v h)
    (hulo : uniformBandFirst D u ≤ t) (huhi : t ≤ uniformBandLast D u)
    (hvlo : uniformBandFirst D v ≤ t) (hvhi : t ≤ uniformBandLast D v) :
    (u, g) = (v, h) := by
  have huv := (uniformTimeBand_eq_of_bounds hD hulo huhi).symm.trans
    (uniformTimeBand_eq_of_bounds hD hvlo hvhi)
  have hug := (Finset.mem_filter.mp hxu).2.2
  have hvg := (Finset.mem_filter.mp hxv).2.2
  apply Prod.ext huv
  exact hug.symm.trans (huv ▸ hvg)

/-- The exact keys lying in one uniform key band form a convex region. -/
def uniformKeyRegion (n D K : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => uniformKeyBand D x = K

theorem uniformKeyRegion_convex (n D K : ℕ) :
    ∀ a ∈ uniformKeyRegion n D K, ∀ e ∈ uniformKeyRegion n D K,
      ∀ x, keyBetween a e x → x ∈ uniformKeyRegion n D K := by
  intro a ha e he x hx
  have haK := (Finset.mem_filter.mp ha).2
  have heK := (Finset.mem_filter.mp he).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases le_total a e with hae | hea
  · have hax : a ≤ x := by simpa only [keyBetween, min_eq_left hae, max_eq_right hae] using hx.1
    have hxe : x ≤ e := by simpa only [keyBetween, min_eq_left hae, max_eq_right hae] using hx.2
    have hlo : uniformKeyBand D a ≤ uniformKeyBand D x := Nat.div_le_div_right hax
    have hhi : uniformKeyBand D x ≤ uniformKeyBand D e := Nat.div_le_div_right hxe
    omega
  · have hex : e ≤ x := by simpa only [keyBetween, min_eq_right hea, max_eq_left hea] using hx.1
    have hxa : x ≤ a := by simpa only [keyBetween, min_eq_right hea, max_eq_left hea] using hx.2
    have hlo : uniformKeyBand D e ≤ uniformKeyBand D x := Nat.div_le_div_right hex
    have hhi : uniformKeyBand D x ≤ uniformKeyBand D a := Nat.div_le_div_right hxa
    omega

end DynamicallySuboptimal.Snapshot
