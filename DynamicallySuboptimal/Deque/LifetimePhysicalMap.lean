import DynamicallySuboptimal.Deque.LifetimePhysicalOrder

namespace DynamicallySuboptimal.Deque.Physical

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Two legal realizations of the same endpoint word, allowing unrelated key universes. -/
structure Synchronized (s : Finset α) (ops : List (Op × α)) (t : Finset β)
    (ps : List (Op × β)) : Prop where
  left : Legal s ops
  right : Legal t ps
  size : s.card = t.card
  shape : ops.map Prod.fst = ps.map Prod.fst

namespace Synchronized

variable {s : Finset α} {ops : List (Op × α)} {t : Finset β} {ps : List (Op × β)}
variable (h : Synchronized s ops t ps)

include h in
theorem length_eq : ops.length = ps.length := by simpa using congrArg List.length h.shape

theorem shapeAt (i : ℕ) (hi : i < ops.length) :
    ops[i].1 = (ps[i]'(h.length_eq ▸ hi)).1 := by
  have eq := congrArg (fun w => w[i]?) h.shape
  simpa [List.getElem?_eq_getElem (l := ops) hi,
    List.getElem?_eq_getElem (l := ps) (h.length_eq ▸ hi)] using eq

include h in
theorem sameCard (i : ℕ) : (before s ops i).card = (before t ps i).card := by
  rw [h.left.card_before, h.right.card_before, h.size, List.map_take, List.map_take, h.shape]

noncomputable def stateEquiv (i : ℕ) : before s ops i ≃o before t ps i :=
  align _ _ (h.sameCard i)

noncomputable def rowEquiv (i : ℕ) (hi : i < ops.length) :
    live (before s ops i) ops[i] ≃o live (before t ps i) (ps[i]'(h.length_eq ▸ hi)) :=
  align _ _ (by rw [(h.left.allowed i hi).card_live, (h.right.allowed i _).card_live,
    h.sameCard, h.shapeAt])

theorem endpoint (i : ℕ) (hi : i < ops.length) :
    (h.rowEquiv i hi ⟨ops[i].2, Finset.mem_insert_self ..⟩).val = (ps[i]'(h.length_eq ▸ hi)).2 :=
  (h.left.allowed i hi).endpoint (h.right.allowed i _) (h.shapeAt i hi) (h.rowEquiv i hi)

theorem agrees_before (i : ℕ) (hi : i < ops.length) {x : α} (hx : x ∈ before s ops i) :
    (h.stateEquiv i ⟨x, hx⟩).val = (h.rowEquiv i hi ⟨x, Finset.mem_insert_of_mem hx⟩).val :=
  (h.left.allowed i hi).agrees_before (h.right.allowed i _) (h.shapeAt i hi) _ _ _

theorem after_mem_live (i : ℕ) (hi : i < ops.length) {x : α} (hx : x ∈ before s ops (i+1)) :
    x ∈ live (before s ops i) ops[i] := by
  rw [before_succ _ _ _ hi] at hx
  exact next_subset_live _ _ hx

theorem agrees_after (i : ℕ) (hi : i < ops.length) {x : α} (hx : x ∈ before s ops (i+1)) :
    (h.stateEquiv (i+1) ⟨x,hx⟩).val =
      (h.rowEquiv i hi ⟨x, after_mem_live i hi hx⟩).val := by
  apply agrees_subsets (h.rowEquiv i hi) (h.stateEquiv (i+1))
    (fun _ hx => after_mem_live i hi hx) (fun _ hx => after_mem_live i (h.length_eq ▸ hi) hx)
  intro z
  rw [before_succ s ops i hi, before_succ t ps i (h.length_eq ▸ hi), next_mem, next_mem, h.shapeAt]
  exact or_congr ((h.left.allowed i hi).eq_endpoint_iff (h.right.allowed i _) (h.shapeAt i hi)
    (h.rowEquiv i hi) z).not Iff.rfl

theorem continuous (i j : ℕ) (hij : i < j) (hj : j < ops.length) {x : α}
    (hs : ∀ k, i < k → k ≤ j → x ∈ before s ops k)
    (hx : x ∈ live (before s ops i) (ops[i]'(by omega)))
    (hy : x ∈ live (before s ops j) ops[j]) :
    (h.rowEquiv i (by omega) ⟨x,hx⟩).val = (h.rowEquiv j hj ⟨x,hy⟩).val := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hx' := hs (j+1) hij le_rfl
    have hs' := h.agrees_before (j+1) hj hx'
    have ht' := h.agrees_after j (by omega) hx'
    rcases Nat.lt_or_eq_of_le (by omega : i ≤ j) with hlt | rfl
    · exact (ih hlt (by omega) (fun k hki hkj => hs k hki (by omega))
        hx (after_mem_live j (by omega) hx')).trans (ht'.symm.trans hs')
    · exact ht'.symm.trans hs'

end Synchronized

/-- Pair a physical run and a signed lifetime run, through the appended draining rows. -/
theorem Legal.exists_synchronized {s : Finset α} {ops : List (Op × α)} (h : Legal s ops) :
    ∃ u rs, Labeled u rs ∧ Synchronized s (Physical.drain s ops) u (rs.map fun r => (r.op,r.key)) := by
  obtain ⟨u, rs, ht, hc, hm⟩ := h.exists_labeled_drain
  refine ⟨u, rs, ht, h.drain, of_labeled ht, hc.symm, ?_⟩
  simpa [List.map_map, Function.comp_def] using hm.symm

end DynamicallySuboptimal.Deque.Physical
