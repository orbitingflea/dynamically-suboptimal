import DynamicallySuboptimal.Deque.LifetimePhysicalDates

namespace DynamicallySuboptimal.Deque.Physical.Lift

open Snapshot

variable {n : ℕ} {s : Finset (Fin n)} {ops : List (Op × Fin n)} {u : Finset ℤ}
variable {rs : List LifetimeRow} (L : Lift s ops u rs)

theorem label_before (j : Fin rs.length) (y : before s ops j) :
    (L.same.stateEquiv j y).val =
    (L.label j ⟨y.val, Finset.mem_insert_of_mem y.property⟩).val :=
  L.same.agrees_before j (L.length_eq.symm ▸ j.isLt) y.property

theorem address_nonraw (j : Fin rs.length) (x : L.activeKeys j) (hn : x.val ≠ (L.atOp j).2) :
    L.labeled.dateColumns.address (L.column j x) = coreAddress rs (L.label j x).val := by
  apply (L.labeled.rowEncoding j).address_of_ne (L.label j x).property
  rw [← L.label_endpoint]
  exact fun he => hn (congrArg Subtype.val ((L.label j).injective (Subtype.ext he)))

variable {X : Fin rs.length → Finset (Fin n)} (hX : ∀ i, X i ⊆ L.activeKeys i)
variable (hraw : ∀ i, (L.atOp i).2 ∈ X i)

include hraw in
theorem height_nonraw (j : Fin rs.length) (x : L.activeKeys j) (hn : x.val ≠ (L.atOp j).2) :
    colHeightBelow (L.grid X hX) (L.column j x) (time j) =
      colHeightBelow (physicalGrid X) x.val (time j) := by
  let y : before s ops j := ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hn⟩
  apply L.height_core hX hraw j y
  rw [L.label_before, L.address_nonraw j x hn]

include hraw in
theorem ray (j : Fin rs.length) (x : L.activeKeys j) (hn : x.val ≠ (L.atOp j).2)
    {z : Fin rs.length} (hz : keyBetween (L.labeled.request j) (L.column j x) z)
    (hp : 0 < colHeightBelow (L.grid X hX) z (time j)) :
    ∃ w : before s ops j, keyBetween (L.atOp j).2 x.val w.val ∧
      colHeightBelow (L.grid X hX) z (time j) = colHeightBelow (physicalGrid X) w.val (time j) ∧
      (z ≠ L.column j x → w.val ≠ x.val) := by
  let c := L.labeled.dateColumns
  let a : L.activeKeys j := ⟨(L.atOp j).2, Finset.mem_insert_self ..⟩
  have ha : c.address (L.labeled.request j) / 2 = rs[j].key := (L.labeled.rowEncoding j).request_key
  have hx := L.address_nonraw j x hn
  have range := c.key_range ha hx hz
  have fat := L.labeled.fitsAt j j.isLt (L.label j x).property
  have fraw := L.labeled.fitsAt j j.isLt (Finset.mem_insert_self rs[j].key rs[j].before)
  have fit : Fits (c.address z / 2) (rs.length-j.val) := by
    unfold Fits at *; obtain ⟨hl,hh⟩ := range
    rcases le_total rs[j].key (L.label j x).val with he|he
    · rw [min_eq_left he] at hl; rw [max_eq_right he] at hh; omega
    · rw [min_eq_right he] at hl; rw [max_eq_left he] at hh; omega
  obtain ⟨hm,ht⟩ := colHeightBelow_mem_of_pos hp
  obtain ⟨w,_,hw⟩ := L.point_of_fits hX ht hm fit
  have hheight := L.height_core hX hraw j w hw
  let v : L.activeKeys j := ⟨w.val, Finset.mem_insert_of_mem w.property⟩
  have hkey : c.address z / 2 = (L.label j v).val := by
    rw [← L.label_before]
    exact hw ▸ c.core_key _
  have hleft : (L.label j a).val = rs[j].key := L.label_endpoint j
  rw [hkey, ← hleft] at range
  have hbetween : keyBetween a.val x.val v.val := by
    rcases le_total a x with hex | hex
    · have le : (L.label j a).val ≤ (L.label j x).val := (L.label j).monotone hex
      rw [min_eq_left le, max_eq_right le] at range
      rw [keyBetween, min_eq_left (show a.val ≤ x.val from hex), max_eq_right (show a.val ≤ x.val from hex)]
      exact ⟨(L.label j).le_iff_le.mp range.1, (L.label j).le_iff_le.mp range.2⟩
    · have le : (L.label j x).val ≤ (L.label j a).val := (L.label j).monotone hex
      rw [min_eq_right le, max_eq_left le] at range
      rw [keyBetween, min_eq_right (show x.val ≤ a.val from hex), max_eq_left (show x.val ≤ a.val from hex)]
      exact ⟨(L.label j).le_iff_le.mp range.1, (L.label j).le_iff_le.mp range.2⟩
  refine ⟨w,hbetween,hheight,?_⟩
  intro hne he
  have hvx : v = x := Subtype.ext he
  apply hne (c.ordered.injective _)
  rw [L.label_before] at hw
  exact hw.trans ((congrArg (fun q => coreAddress rs (L.label j q).val) hvx).trans hx.symm)

include hraw in
theorem weakRecord (j : Fin rs.length) (x : L.activeKeys j) (hn : x.val ≠ (L.atOp j).2)
    (hw : ∀ w ∈ before s ops j, keyBetween (L.atOp j).2 x.val w →
      colHeightBelow (physicalGrid X) w (time j) ≤ colHeightBelow (physicalGrid X) x.val (time j)) :
    WeakPreviousRecord (L.grid X hX) (L.labeled.request j) (L.column j x) (time j) := by
  intro z hz
  rw [L.height_nonraw hX hraw j x hn]
  by_cases hp : 0 < colHeightBelow (L.grid X hX) z (time j)
  · obtain ⟨w,hr,hd,_⟩ := L.ray hX hraw j x hn hz hp
    exact hd.le.trans (hw w w.property hr)
  · exact (le_of_not_gt hp).trans (colHeightBelow_nonneg ..)

include hraw in
theorem strictRecord (j : Fin rs.length) (x : L.activeKeys j) (hn : x.val ≠ (L.atOp j).2)
    (hp : 0 < colHeightBelow (physicalGrid X) x.val (time j))
    (hw : ∀ w ∈ before s ops j, keyBetween (L.atOp j).2 x.val w → w ≠ x.val →
      colHeightBelow (physicalGrid X) w (time j) < colHeightBelow (physicalGrid X) x.val (time j)) :
    StrictPreviousRecord (L.grid X hX) (L.labeled.request j) (L.column j x) (time j) := by
  have he := L.height_nonraw hX hraw j x hn
  refine ⟨fun eq => hn (congrArg Subtype.val (L.column_injective j (eq.trans (L.column_endpoint j).symm))),
    he ▸ hp, ?_⟩
  intro z hz hne
  rw [he]
  by_cases hl : 0 < colHeightBelow (L.grid X hX) z (time j)
  · obtain ⟨w,hr,hd,hdiff⟩ := L.ray hX hraw j x hn hz hl
    exact hd.trans_lt (hw w w.property hr (hdiff hne))
  · exact (le_of_not_gt hl).trans_lt hp

end DynamicallySuboptimal.Deque.Physical.Lift
