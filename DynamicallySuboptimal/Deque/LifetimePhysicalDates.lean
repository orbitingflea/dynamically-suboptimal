import DynamicallySuboptimal.Deque.LifetimePhysicalGrid
import DynamicallySuboptimal.Deque.LifetimePhysicalNoUpdate

/-! Identification of past physical touches with the first columns of surviving lifetimes. -/

namespace DynamicallySuboptimal.Deque.Physical.Lift

open Snapshot

variable {n : ℕ} {s : Finset (Fin n)} {ops : List (Op × Fin n)} {u : Finset ℤ}
variable {rs : List LifetimeRow} (L : Lift s ops u rs)

def time (i : Fin rs.length) : ℤ := (i.val : ℤ)+1

/-- Its past split address agrees with the lifetime core if the signed label still fits. -/
theorem core_of_fits {i j : Fin rs.length} (hij : i < j) (x : L.activeKeys i)
    (hf : Fits (L.label i x).val (rs.length-j.val)) :
    L.labeled.dateColumns.address (L.column i x) = coreAddress rs (L.label i x).val := by
  have hfit := hf.mono (show rs.length-j.val ≤ rs.length-(i.val+1) by omega)
  have hnext := ((L.labeled.atRow i i.isLt).next (L.label i x).property).resolve_right
    (not_not_intro hfit)
  apply (L.labeled.rowEncoding i).address_of_survivor (L.label i x).property
  cases hp : rs[i].op.isPush with
  | true => exact Or.inr rfl
  | false =>
    change rs[i.val].op.isPush = false at hp
    exact Or.inl (Finset.mem_erase.mp (show (L.label i x).val ∈ rs[i].before.erase rs[i].key by
      simpa [LifetimeRow.after, hp] using hnext)).1

/-- A previously touched signed label inside the current bounds still denotes its original
physical value. In particular, two disjoint stays of a physical key cannot be conflated. -/
theorem physical_of_fits {i j : Fin rs.length} (hij : i < j) (x : L.activeKeys i)
    (hf : Fits (L.label i x).val (rs.length-j.val)) :
    ∃ y : before s ops j, y.val = x.val ∧ (L.same.stateEquiv j y).val = (L.label i x).val := by
  let o := L.same.rowEquiv i (L.length_eq.symm ▸ i.isLt)
  let lj := (L.label i x).val
  have surv : Survives u (rs.map fun r => (r.op,r.key)) lj (time i) j := by
    refine ⟨by unfold time; exact_mod_cast Nat.add_lt_add_right hij 1, ?_⟩
    intro k hkj hlo
    rw [before_of_labeled L.labeled k (lt_of_le_of_lt hkj j.isLt)]
    apply L.labeled.before_of_live i k (by unfold time at hlo; omega) (by omega) (L.label i x).property
    exact hf.mono (by omega)
  have hj' : j.val < (rs.map fun r => (r.op,r.key)).length := by simp
  let w := L.same.stateEquiv j
  let v : before u (rs.map fun r => (r.op,r.key)) j := ⟨lj, surv.2 j le_rfl surv.1⟩
  let y := w.symm v
  refine ⟨y, ?_, congrArg Subtype.val (w.apply_symm_apply v)⟩
  have hcont := L.same.symm.row_to_upper (x := lj) hij hj' le_rfl surv (o x).property
  have er : L.same.symm.rowEquiv i (by simp) = o.symm := Subsingleton.elim _ _
  have es : L.same.symm.stateEquiv j = w.symm := Subsingleton.elim _ _
  rw [er, es] at hcont
  let x' : live (before s ops i.val) (ops[i.val]'(L.length_eq.symm ▸ i.isLt)) := x
  have hcont' : (o.symm (o x')).val = y.val := hcont
  exact hcont'.symm.trans (congrArg Subtype.val (o.symm_apply_apply x'))

theorem column_decode (i : Fin rs.length) (x : L.activeKeys i) :
    L.labeled.dateColumns.address (L.column i x) / 2 = (L.label i x).val :=
  (L.labeled.rowEncoding i).decode (L.label i x).property

noncomputable def physicalGrid (X : Fin rs.length → Finset (Fin n)) : History n :=
  historyFromTrace ∅ 1 (List.ofFn X)

theorem mem_physicalGrid (X : Fin rs.length → Finset (Fin n)) (p : Point n) :
    p ∈ physicalGrid X ↔ ∃ i, p.1 ∈ X i ∧ p.2 = time i := by
  rw [physicalGrid, mem_historyFromTrace]
  simp only [Finset.notMem_empty, false_or, List.length_ofFn, List.getElem_ofFn, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨k,hk,hx,ht⟩
    exact ⟨⟨k,hk⟩,hx,by simpa [time,add_comm] using ht⟩
  · rintro ⟨i,hx,ht⟩
    exact ⟨i,i.isLt,hx,by simpa [time,add_comm] using ht⟩

variable {X : Fin rs.length → Finset (Fin n)} (hX : ∀ i, X i ⊆ L.activeKeys i)
variable (hraw : ∀ i, (L.atOp i).2 ∈ X i)

/-- Any positive lifted predecessor whose label fits has a live physical counterpart at the same
old date, and the lifted column must be that lifetime's first column. -/
theorem point_of_fits {z : Fin rs.length} {t : ℤ} {j : Fin rs.length} (ht : t < time j)
    (hmem : (z,t) ∈ L.grid X hX) (hf : Fits (L.labeled.dateColumns.address z / 2) (rs.length-j.val)) :
    ∃ y : before s ops j, (y.val,t) ∈ physicalGrid X ∧
      L.labeled.dateColumns.address z = coreAddress rs (L.same.stateEquiv j y).val := by
  obtain ⟨i,x,he,htx⟩ := L.mem_grid.mp hmem
  change z = _ at he
  change t = time i at htx
  subst z t
  let v : L.activeKeys i := ⟨x.val, hX i x.property⟩
  have hij : i < j := by unfold time at ht; exact_mod_cast (by omega : i.val < j.val)
  rw [L.column_decode] at hf
  obtain ⟨y,hy,hk⟩ := L.physical_of_fits hij v hf
  refine ⟨y, (mem_physicalGrid X _).mpr ⟨i, hy ▸ x.property, rfl⟩, ?_⟩
  rw [hk]
  exact L.core_of_fits hij v hf

include hraw in
/-- For every currently present key, the physical previous date exactly equals the date
of the first split column. A raw insertion becomes a touch in this column. -/
theorem height_core (j : Fin rs.length) (y : before s ops j) {z : Fin rs.length}
    (hz : L.labeled.dateColumns.address z = coreAddress rs (L.same.stateEquiv j y).val) :
    colHeightBelow (L.grid X hX) z (time j) = colHeightBelow (physicalGrid X) y.val (time j) := by
  let key := (L.same.stateEquiv j y).val
  have hyf : Fits key (rs.length-j.val) := by
    apply L.labeled.fitsAt j j.isLt
    apply Finset.mem_insert_of_mem
    rw [← before_of_labeled L.labeled j j.isLt]
    exact (L.same.stateEquiv j y).property
  have hf : Fits (L.labeled.dateColumns.address z / 2) (rs.length-j.val) := by
    rw [hz]
    exact (L.labeled.dateColumns.core_key key) ▸ hyf
  apply le_antisymm
  · by_cases hp : 0 < colHeightBelow (L.grid X hX) z (time j)
    · obtain ⟨hm,ht⟩ := colHeightBelow_mem_of_pos hp
      obtain ⟨w,hw,ha⟩ := L.point_of_fits hX ht hm hf
      have he : w = y := (L.same.stateEquiv j).injective (Subtype.ext
        ((core_strictMono rs).injective (ha.symm.trans hz)))
      exact le_colHeightBelow_of_mem (he ▸ hw) ht
    · exact (le_of_not_gt hp).trans (colHeightBelow_nonneg ..)
  · by_cases hp : 0 < colHeightBelow (physicalGrid X) y.val (time j)
    · set d := colHeightBelow (physicalGrid X) y.val (time j) with hd
      obtain ⟨hm,ht⟩ := colHeightBelow_mem_of_pos hp
      obtain ⟨i,hxi,htx⟩ := (mem_physicalGrid X _).mp hm
      change d = time i at htx
      have hi : i < j := by
        change d < time j at ht
        rw [htx] at ht
        unfold time at ht
        exact_mod_cast (by omega : i.val < j.val)
      let v : L.activeKeys i := ⟨y.val,hX i hxi⟩
      have surv : Survives s ops y.val d j := by
        apply survives_of_no_update (j := ⟨j,L.length_eq.symm ▸ j.isLt⟩) d ht y.property
        intro k hkj hdk hk
        change k < j.val at hkj
        let a : Fin rs.length := ⟨k, lt_trans hkj j.isLt⟩
        have hmem : (y.val,time a) ∈ physicalGrid X := (mem_physicalGrid X _).mpr
          ⟨a, hk ▸ hraw a, rfl⟩
        have ha := le_colHeightBelow_of_mem hmem (show time a < time j by unfold time; dsimp [a]; omega)
        change time a ≤ d at ha
        exact (not_lt_of_ge ha) hdk
      have hkey : (L.label i v).val = key :=
        L.same.row_to_upper hi (L.length_eq.symm ▸ j.isLt) htx.le surv v.property
      have hcolumn : L.column i v = z := L.labeled.dateColumns.ordered.injective
        ((L.core_of_fits hi v (hkey.symm ▸ hyf)).trans ((congrArg (coreAddress rs) hkey).trans hz.symm))
      have hlift : (z,d) ∈ L.grid X hX := L.mem_grid.mpr ⟨i, ⟨y.val,hxi⟩, hcolumn.symm, htx⟩
      exact le_colHeightBelow_of_mem hlift ht
    · exact (le_of_not_gt hp).trans (colHeightBelow_nonneg ..)

end DynamicallySuboptimal.Deque.Physical.Lift
