import DynamicallySuboptimal.Geometry.Grid

/-!
# Previous-Date Records and Dated Barriers

Pure grid definitions for strict and weak previous-date records, dated-barrier
implications, ray separation, and next-contact uniqueness.
-/

namespace DynamicallySuboptimal.Snapshot

/-- A nonraw key has a positive previous date strictly above every
intervening key, including the raw key. -/
def StrictPreviousRecord {n : ℕ} (G : History n) (a x : Fin n) (t : ℤ) : Prop :=
  x ≠ a ∧ 0 < colHeightBelow G x t ∧
    ∀ y, keyBetween a x y → y ≠ x →
      colHeightBelow G y t < colHeightBelow G x t

/-- Weak visibility compares previous dates without breaking ties. -/
def WeakPreviousRecord {n : ℕ} (G : History n) (a x : Fin n) (t : ℤ) : Prop :=
  ∀ y, keyBetween a x y → colHeightBelow G y t ≤ colHeightBelow G x t

/-- One step of the dated-barrier argument. Both endpoints have been
touched since `lo`, and the interior target has not. A weakly visible
receipt at the target must have its raw access inside the bracket. -/
theorem raw_between_of_dated_barriers {n : ℕ} {G : History n}
    {a e x raw : Fin n} {lo ta te t : ℤ}
    (hlo : 0 < lo) (hax : a < x) (hxe : x < e)
    (ha : (a, ta) ∈ G) (he : (e, te) ∈ G)
    (hloa : lo ≤ ta) (hloe : lo ≤ te) (hat : ta < t) (het : te < t)
    (habsent : ∀ v, lo ≤ v → v < t → (x, v) ∉ G)
    (hvisible : WeakPreviousRecord G raw x t) :
    a ≤ raw ∧ raw ≤ e := by
  have hheight : colHeightBelow G x t < lo := by
    by_contra h
    have hpos : 0 < colHeightBelow G x t := by omega
    obtain ⟨hmem, hlt⟩ := colHeightBelow_mem_of_pos hpos
    exact habsent _ (by omega) hlt hmem
  constructor
  · by_contra h
    have hra : raw < a := lt_of_not_ge h
    have hkey : keyBetween raw x a := by
      simp only [keyBetween, min_eq_left (le_of_lt (lt_trans hra hax)),
        max_eq_right (le_of_lt (lt_trans hra hax))]
      exact ⟨le_of_lt hra, le_of_lt hax⟩
    have hle := (le_colHeightBelow_of_mem ha hat).trans (hvisible a hkey)
    omega
  · by_contra h
    have her : e < raw := lt_of_not_ge h
    have hkey : keyBetween raw x e := by
      simp only [keyBetween, min_eq_right (le_of_lt (lt_trans hxe her)),
        max_eq_left (le_of_lt (lt_trans hxe her))]
      exact ⟨le_of_lt hxe, le_of_lt her⟩
    have hle := (le_colHeightBelow_of_mem he het).trans (hvisible e hkey)
    omega

/-- The full dated-barrier statement for a finite weakly visible grid.
If the target is absent throughout a slab whose endpoints were touched,
then it remains absent until a raw access enters the endpoint bracket. -/
theorem not_mem_after_slab_of_dated_barriers {n : ℕ} {G : History n}
    (raw : ℤ → Fin n)
    (hvisible : ∀ p ∈ G, p.1 ≠ raw p.2 → WeakPreviousRecord G (raw p.2) p.1 p.2)
    {a e x : Fin n} {lo hi ta te t : ℤ}
    (hlo : 0 < lo) (hax : a < x) (hxe : x < e)
    (ha : (a, ta) ∈ G) (he : (e, te) ∈ G)
    (hloa : lo ≤ ta) (hloe : lo ≤ te) (hahi : ta ≤ hi) (hehi : te ≤ hi)
    (habsent : ∀ v, lo ≤ v → v ≤ hi → (x, v) ∉ G)
    (hraw : ∀ v, hi < v → v ≤ t → ¬ (a ≤ raw v ∧ raw v ≤ e))
    (hht : hi < t) :
    (x, t) ∉ G := by
  classical
  intro hxt
  let V := (colRowsBelow G x (t + 1)).filter (lo ≤ ·)
  have hV : V.Nonempty := ⟨t, Finset.mem_filter.mpr
    ⟨mem_colRowsBelow.mpr ⟨hxt, by omega⟩, by omega⟩⟩
  let v := V.min' hV
  obtain ⟨hvrows, hlov⟩ := Finset.mem_filter.mp (Finset.min'_mem V hV)
  obtain ⟨hxv, hvt⟩ := mem_colRowsBelow.mp hvrows
  have hhiv : hi < v := by
    by_contra h
    exact habsent v hlov (by omega) hxv
  have hfirst : ∀ u, lo ≤ u → u < v → (x, u) ∉ G := by
    intro u hlou huv hxu
    have huV : u ∈ V := Finset.mem_filter.mpr
      ⟨mem_colRowsBelow.mpr ⟨hxu, by omega⟩, hlou⟩
    have := Finset.min'_le V _ huV
    omega
  have hxraw : x ≠ raw v := by
    intro heq
    apply hraw v hhiv (by omega)
    rw [← heq]
    exact ⟨le_of_lt hax, le_of_lt hxe⟩
  apply hraw v hhiv (by omega)
  exact raw_between_of_dated_barriers hlo hax hxe ha he hloa hloe
    (by omega) (by omega) hfirst (hvisible (x, v) hxv hxraw)

/-- Representatives with the same source date have separated rightward
rays: a source point at the nearer key blocks every raw at or left of it
from strictly seeing a farther representative with that source date. -/
theorem right_representatives_separated {n : ℕ} {G : History n}
    {raw x y : Fin n} {s t : ℤ}
    (hxy : x < y) (hsource : (x, s) ∈ G) (hst : s < t)
    (hydate : colHeightBelow G y t = s)
    (hyrecord : StrictPreviousRecord G raw y t) :
    x < raw := by
  by_contra h
  have hrawx : raw ≤ x := le_of_not_gt h
  have hrawy : raw < y := lt_of_le_of_lt hrawx hxy
  have hkey : keyBetween raw y x := by
    simpa only [keyBetween, min_eq_left (le_of_lt hrawy),
      max_eq_right (le_of_lt hrawy)] using And.intro hrawx (le_of_lt hxy)
  have hlt := hyrecord.2.2 x hkey (ne_of_lt hxy)
  have hle := le_colHeightBelow_of_mem hsource hst
  omega

end DynamicallySuboptimal.Snapshot
