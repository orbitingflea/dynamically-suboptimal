import DynamicallySuboptimal.Deque.LifetimeTrace

namespace DynamicallySuboptimal.Deque

variable {s : Finset ℤ} {rs : List LifetimeRow}

theorem EndpointData.next {r : LifetimeRow} {t : ℕ} (v : EndpointData r t)
    {k : ℤ} (hk : k ∈ r.live) : k ∈ r.after ∨ ¬ Fits k t := by
  by_cases hp : r.op.isPush = true
  · left
    simpa [LifetimeRow.after, hp, LifetimeRow.live] using hk
  · have hpop : r.op.isPush = false := Bool.eq_false_iff.mpr hp
    by_cases he : k = r.key
    · right
      rw [he, v.deletion hpop]
      unfold Fits
      split <;> omega
    · left
      simpa [LifetimeRow.live, LifetimeRow.after, hpop, he] using hk

namespace Labeled

theorem atRow (h : Labeled s rs) (i : ℕ) (hi : i < rs.length) :
    EndpointData rs[i] (rs.length - (i+1)) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons v _ ih =>
    cases i with
    | zero => simpa using v
    | succ i => simpa using ih i (by simpa using hi)

theorem fitsAt (h : Labeled s rs) (i : ℕ) (hi : i < rs.length) {k : ℤ}
    (hk : k ∈ rs[i].live) : Fits k (rs.length-i) := by
  have e := (h.atRow i hi).bounds k hk
  have hsub : rs.length - (i+1) + 1 = rs.length - i := by omega
  rwa [hsub] at e

theorem before_of_start (h : Labeled s rs) {k : ℤ} (hk : k ∈ s)
    (j : ℕ) (hj : j < rs.length) (hf : Fits k (rs.length-j)) : k ∈ rs[j].before := by
  induction h generalizing j with
  | nil => simp at hj
  | @cons r rs v _ ih =>
    cases j with
    | zero => exact hk
    | succ j =>
      have hfit : Fits k (rs.length-j) := by simpa using hf
      have hn := (v.next (Finset.mem_insert_of_mem hk)).resolve_right
        (not_not_intro (hfit.mono (Nat.sub_le ..)))
      exact ih hn j (by simpa using hj) hfit

/-- A lifetime seen earlier which still fits the current time interval is already present. -/
theorem before_of_live (h : Labeled s rs) (i j : ℕ) (hij : i < j) (hj : j < rs.length)
    {k : ℤ} (hk : k ∈ (rs[i]'(by omega)).live) (hf : Fits k (rs.length-j)) :
    k ∈ rs[j].before := by
  induction h generalizing i j with
  | nil => simp at hj
  | @cons r rs v ht ih =>
    cases j with
    | zero => omega
    | succ j =>
      have hfit : Fits k (rs.length-j) := by simpa using hf
      cases i with
      | zero =>
        have hn := (v.next hk).resolve_right (not_not_intro (hfit.mono (Nat.sub_le ..)))
        exact ht.before_of_start hn j (by simpa using hj) hfit
      | succ i => exact ih i j (by omega) (by simpa using hj) hk hfit

/-- Every live lifetime has a closing operation. -/
theorem death_from_start (h : Labeled s rs) {k : ℤ} (hk : k ∈ s) :
    ∃ r ∈ rs, r.key = k ∧ r.op.isPush = false := by
  induction h with
  | nil => simp at hk
  | @cons r rs v _ ih =>
    by_cases he : r.key = k
    · exact ⟨r, by simp, he, v.membership.mp (he ▸ hk)⟩
    · have hn : k ∈ r.after := by
        unfold LifetimeRow.after
        split <;> simp [hk, Ne.symm he]
      obtain ⟨d, hd, hdk, hdop⟩ := ih hn
      exact ⟨d, List.mem_cons_of_mem _ hd, hdk, hdop⟩

private theorem raw_range (r : LifetimeRow) : 2*r.key ≤ r.raw ∧ r.raw ≤ 2*r.key+1 := by
  unfold LifetimeRow.raw
  split <;> omega

theorem raw_injective (h : Labeled s rs) (i j : ℕ) (hij : i < j) (hj : j < rs.length) :
    (rs[i]'(by omega)).raw ≠ rs[j].raw := by
  let a := rs[i]'(by omega)
  let b := rs[j]
  change a.raw ≠ b.raw
  intro he
  have ha := raw_range a
  have hb := raw_range b
  have hk : a.key = b.key := by omega
  have hbfit := h.fitsAt j hj (Finset.mem_insert_self b.key b.before)
  have haLive : a.key ∈ a.live := Finset.mem_insert_self ..
  have hbefore : b.key ∈ b.before := by
    rw [← hk]
    exact h.before_of_live i j hij hj haLive (hk ▸ hbfit)
  have hbpop := (h.atRow j hj).membership.mp hbefore
  have hapop : a.op.isPush = false := by
    unfold LifetimeRow.raw at he
    change b.op.isPush = false at hbpop
    simp [hbpop, hk] at he
    cases hp : a.op.isPush <;> simp [hp] at he ⊢
  have hd := (h.atRow i (by omega)).deletion hapop
  change a.key = _ at hd
  unfold Fits at hbfit
  split at hd <;> omega

theorem raw_nodup (h : Labeled s rs) : (rs.map LifetimeRow.raw).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa using h.raw_injective i j hij (by simpa using hj)

theorem excludesFive (h : Labeled s rs) (i j k l m : Fin rs.length)
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hlm : l < m)
    (hda : rs[l].raw < rs[i].raw) (hac : rs[i].raw < rs[k].raw)
    (hcb : rs[k].raw < rs[j].raw) (hbe : rs[j].raw < rs[m].raw) : False := by
  let a := rs[i]
  let b := rs[j]
  let c := rs[k]
  let d := rs[l]
  let e := rs[m]
  change d.raw < a.raw at hda
  change a.raw < c.raw at hac
  change c.raw < b.raw at hcb
  change b.raw < e.raw at hbe
  have ra := raw_range a
  have rb := raw_range b
  have rc := raw_range c
  have rd := raw_range d
  have re := raw_range e
  have v := h.atRow k k.isLt
  have hd := h.fitsAt l l.isLt (Finset.mem_insert_self d.key d.before)
  have he := h.fitsAt m m.isLt (Finset.mem_insert_self e.key e.before)
  have hc := h.fitsAt k k.isLt (Finset.mem_insert_self c.key c.before)
  have ia : i.val < k.val := lt_trans hij hjk
  have jb : j.val < k.val := hjk
  have kl : k.val < l.val := hkl
  have km : k.val < m.val := lt_trans hkl hlm
  have ck := k.isLt
  by_cases hp : c.op.isPush = true
  · have fresh : c.key ∉ c.before := fun hmem => by
      have hpop : c.op.isPush = false := v.membership.mp hmem
      simp [hp] at hpop
    by_cases hmin : c.op.isMin = true
    · have hfa : Fits a.key (rs.length-k.val) := by unfold Fits at *; omega
      have hab := h.before_of_live i k ia k.isLt (Finset.mem_insert_self a.key a.before) hfa
      have ha' := v.min_le hmin a.key (Finset.mem_insert_of_mem hab)
      change c.key ≤ a.key at ha'
      exact fresh ((show a.key = c.key by omega) ▸ hab)
    · have hfb : Fits b.key (rs.length-k.val) := by unfold Fits at *; omega
      have hbb := h.before_of_live j k jb k.isLt (Finset.mem_insert_self b.key b.before) hfb
      have hb' := v.le_max (Bool.eq_false_iff.mpr hmin) b.key (Finset.mem_insert_of_mem hbb)
      change b.key ≤ c.key at hb'
      exact fresh ((show b.key = c.key by omega) ▸ hbb)
  · have hdel := v.deletion (Bool.eq_false_iff.mpr hp)
    change c.key = _ at hdel
    unfold Fits at *
    split at hdel <;> omega

end Labeled
end DynamicallySuboptimal.Deque
