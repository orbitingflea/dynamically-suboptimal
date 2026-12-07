import DynamicallySuboptimal.Deque.Greedy
import DynamicallySuboptimal.Deque.LifetimePhysicalRecords
import DynamicallySuboptimal.Deque.Operations
import DynamicallySuboptimal.PatternAvoidance.PatternLinearSnapshot
import DynamicallySuboptimal.PatternAvoidance.SnapshotUnitFamilies
import Mathlib.Algebra.BigOperators.Fin

/-! The actual ordinary-Greedy touches on a drained trace give a strict representative
snapshot on the split lifetime columns. Counting and prefix preservation then bound
every legal trace, including repeated deletion and reinsertion of the same key. -/

namespace DynamicallySuboptimal.Deque.Greedy

open Physical Snapshot

namespace Encoding

variable {n : ℕ} {s : Finset (Fin n)} {ops : List (Operations.KeyedOp n)}
variable {u : Finset ℤ} {rs : List LifetimeRow} (L : Physical.Lift s ops u rs)
variable (H : History n)

def index (i : Fin rs.length) : Fin ops.length := Fin.cast L.length_eq.symm i

noncomputable def marks (i : Fin rs.length) := touches s H ops (index L i)

theorem live_marks (i : Fin rs.length) : marks L H i ⊆ L.activeKeys i := live (index L i)

theorem raw_mark (i : Fin rs.length) : (L.atOp i).2 ∈ marks L H i := raw_mem (index L i)

variable (hH : ∀ p ∈ H, p.2 ≤ 0)
include hH in
private theorem previous_mem (i : Fin rs.length) {x : Fin n} {d : ℤ}
    (hd : 0 < d) (ht : d < Lift.time i) :
    (x,d) ∈ Lift.physicalGrid (marks L H) ↔ (x,d) ∈ past s H ops i := by
  rw [Lift.mem_physicalGrid, mem_past]
  constructor
  · rintro ⟨j, hx, hr⟩
    refine Or.inr ⟨index L j, ?_, hx, hr⟩
    change d = (j.val : ℤ)+1 at hr
    change d < (i.val : ℤ)+1 at ht
    change j.val < i.val
    omega
  · rintro (h | ⟨j, _, hx, hr⟩)
    · exact ((not_le.mpr hd) (hH (x,d) h)).elim
    · exact ⟨Fin.cast L.length_eq j, hx, hr⟩

include hH in
/-- Between an extra touched key and the raw key, a positive intervening
date would have to be strictly below the generating rectangle. -/
private theorem compare_heights (i : Fin rs.length) {x : Fin n} (hm : x ∈ marks L H i)
    (hn : x ≠ (L.atOp i).2) (z : Fin n) (hz : keyBetween (L.atOp i).2 x z) (hne : z ≠ x) :
    let d := fun k => colHeightBelow (Lift.physicalGrid (marks L H)) k (Lift.time i)
    d z ≤ d x ∧ (0 < d x → d z < d x) := by
  let d := fun k => colHeightBelow (Lift.physicalGrid (marks L H)) k (Lift.time i)
  change d z ≤ d x ∧ (0 < d x → d z < d x)
  obtain ⟨b, _, _, hempty⟩ := (mem_row.mp hm).resolve_left hn
  by_cases hp : 0 < d z
  · obtain ⟨hzm, hzt⟩ := colHeightBelow_mem_of_pos hp
    have hb : d z < b := by
      by_contra! hb
      have hq := hempty.2.2 (z, d z) ((previous_mem L H hH i hp hzt).mp hzm)
        ⟨hz, hb, by have : d z < (i.val : ℤ) + 1 := hzt; simp only [index, Fin.val_cast]; omega⟩
      exact hne (congrArg Prod.fst hq)
    have hbt : b < Lift.time i := by simpa [Lift.time, index] using hempty.2.1
    have hbx : b ≤ d x := le_colHeightBelow_of_mem
      ((previous_mem L H hH i (hp.trans hb) hbt).mpr hempty.1) hbt
    exact ⟨hb.le.trans hbx, fun _ => hb.trans_le hbx⟩
  · have hz0 := le_of_not_gt hp
    exact ⟨hz0.trans (colHeightBelow_nonneg ..), fun hx => hz0.trans_lt hx⟩

private theorem access_eq (i : Fin rs.length) {p : Point rs.length} (ht : p.2 = Lift.time i) :
    accessColAt L.labeled.accesses p = L.labeled.request i := by
  have hi : i.val < L.labeled.accesses.length := by simp
  rw [accessColAt_eq_getElem _ hi (by simpa [Lift.time] using ht), Labeled.getElem_accesses]

noncomputable def snapshot : RepresentativeSnapshot L.labeled.accesses where
  grid := L.grid (marks L H) (live_marks L H)
  row_bounds p hp := by
    obtain ⟨i,x,_,hr⟩ := L.mem_grid.mp hp
    rw [hr, Labeled.length_accesses]
    omega
  weak_visibility p hp hn := by
    obtain ⟨i,w,hx,ht⟩ := L.mem_grid.mp hp
    have ha := access_eq L i ht
    let x : L.activeKeys i := ⟨w.val, live_marks L H i w.property⟩
    have hne : w.val ≠ (L.atOp i).2 := by
      intro h
      have he : x = ⟨(L.atOp i).2, Finset.mem_insert_self ..⟩ := Subtype.ext h
      exact hn (hx.trans ((congrArg (L.column i) he).trans ((L.column_endpoint i).trans ha.symm)))
    rw [ha,hx,ht]
    apply L.weakRecord (live_marks L H) (raw_mark L H) i x hne
    intro y _ hbetween
    by_cases hy : y = w.val
    · exact hy ▸ le_rfl
    · exact (compare_heights L H hH i w.property hne y hbetween hy).1

private theorem representative {p : Point rs.length} (hp : p ∈ (snapshot L H hH).grid)
    (hraw : p ∉ initialGrid L.labeled.accesses) (hpos : 0 < (snapshot L H hH).previousDate p) :
    (snapshot L H hH).IsRepresentative p := by
  refine ⟨hp, hraw, ?_⟩
  obtain ⟨i,w,hx,ht⟩ := L.mem_grid.mp hp
  have ha := access_eq L i ht
  let x : L.activeKeys i := ⟨w.val, live_marks L H i w.property⟩
  have hne : w.val ≠ (L.atOp i).2 := by
    intro h
    have he : x = ⟨(L.atOp i).2, Finset.mem_insert_self ..⟩ := Subtype.ext h
    have hc := hx.trans ((congrArg (L.column i) he).trans ((L.column_endpoint i).trans ha.symm))
    exact hraw (by simpa only [← hc, Prod.eta] using (snapshot L H hH).originalAt_mem_initialGrid hp)
  change 0 < colHeightBelow (L.grid _ _) p.1 p.2 at hpos
  rw [hx,ht] at hpos
  change 0 < colHeightBelow (L.grid _ _) (L.column i x) (Lift.time i) at hpos
  rw [L.height_nonraw (live_marks L H) (raw_mark L H) i x hne] at hpos
  rw [ha,hx,ht]
  apply L.strictRecord (live_marks L H) (raw_mark L H) i x hne hpos
  intro y _ hbetween hy
  exact (compare_heights L H hH i w.property hne y hbetween hy).2 hpos

theorem card_le_profile :
    let S := snapshot L H hH
    (S.grid.card : ℝ) ≤ 3 * L.labeled.accesses.length + S.twoDirectionProfile 1 := by
  let S := snapshot L H hH
  have hgrid := S.card_grid_le_twice_length_add_representatives L.labeled.length_accesses
    (fun _ hp hraw hpos => representative L H hH hp hraw hpos)
  have hc : (S.grid.card : ℝ) ≤ 2 * L.labeled.accesses.length + S.representatives.card := by
    exact_mod_cast hgrid
  exact show (S.grid.card : ℝ) ≤ _ by
    linarith only [hc, S.card_representatives_le_length_add_twoDirectionProfile_one]

theorem card_eq_cost : (snapshot L H hH).grid.card = cost s H ops := by
  change (L.grid _ _).card = _
  rw [L.grid_card, cost, List.sum_ofFn]
  exact Fintype.sum_equiv (Fin.castOrderIso L.length_eq.symm).toEquiv _ _ (fun _ => rfl)

end Encoding

/-- A uniform linear touch bound for ordinary geometric Greedy under legal deque updates,
for every physical key universe and every initial history on nonpositive rows. -/
theorem exists_cost_le_mul_initial_add_length :
    ∃ C : ℕ, ∀ {n : ℕ} (s : Finset (Fin n)) (H : History n)
      (ops : List (Operations.KeyedOp n)), (∀ p ∈ H, p.2 ≤ 0) → Physical.Legal s ops →
      cost s H ops ≤ C * (s.card + ops.length) := by
  obtain ⟨C,hC⟩ := RepresentativeSnapshot.exists_card_snapshot_le_mul_length_of_avoidsPermutation
    pattern24315 3 (by decide)
  refine ⟨2*C, fun {n} s H ops hH hl => ?_⟩
  obtain ⟨u, rs, hlabel, hsync⟩ := hl.exists_synchronized
  let L : Physical.Lift s (Physical.drain s ops) u rs := ⟨hlabel,hsync⟩
  have hp := hC _ L.labeled.accesses (Encoding.snapshot L H hH) L.labeled.strictPermutation
    L.labeled.avoids24315 (Encoding.card_le_profile L H hH)
  rw [Encoding.card_eq_cost, L.labeled.length_accesses, ← L.length_eq] at hp
  have hlen := congrArg List.length (Physical.shape_drain hl)
  simp only [List.length_map, length_drain hl.shape] at hlen
  have hi : pushCount (ops.map Prod.fst) ≤ ops.length := by
    simpa [pushCount] using (List.countP_le_length (p := Op.isPush) (l := ops.map Prod.fst))
  calc
    cost s H ops ≤ cost s H (Physical.drain s ops) := cost_le_append _
    _ ≤ C * (Physical.drain s ops).length := hp
    _ ≤ C * (2 * (s.card + ops.length)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- Ordinary geometric Greedy from any prescribed initial search tree, allowing arbitrary
legal minimum/maximum insertions, deletions and reinsertions of physical keys. -/
theorem exists_fromTree_cost_le_mul_initial_add_length :
    ∃ C : ℕ, ∀ {n : ℕ} (s : Finset (Fin n)) (T : BST.BSTree s.card)
      (ops : List (Operations.KeyedOp n)), Physical.Legal s ops →
      cost s (Operations.treeHistory s T) ops ≤ C * (s.card + ops.length) := by
  obtain ⟨C,hC⟩ := exists_cost_le_mul_initial_add_length
  exact ⟨C, fun s T ops hl => hC s _ ops (Operations.treeHistory_nonpositive s T) hl⟩

end DynamicallySuboptimal.Deque.Greedy
