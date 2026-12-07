import DynamicallySuboptimal.Deque.SplayRotations
import DynamicallySuboptimal.Deque.SplayLocal
import DynamicallySuboptimal.Deque.DateUpdate

/-! A linear total search-path bound for arbitrary full deque sequences on bottom-up splay trees. -/

namespace DynamicallySuboptimal.Deque.Splay

open DynamicallySuboptimal.Geometry Snapshot BST

private theorem records_for_labels {n : ℕ} (c : DateColumns n)
    {s : Finset ℤ} {rs : List LifetimeRow} (h : Labeled s rs)
    (encodes : ∀ r ∈ rs, Nonempty (c.RowEncoding r))
    (t : ℕ) (u : BinaryTree (Entry ℤ)) (past : History n)
    (hkeys : OnKeys u s) (hv : Valid u) (ho : Older t u) (hb : HistoryBelow past t)
    (hg : c.Agrees past t rs.length u) :
    ∃ records : List (MarkedRow n),
      MarkedRow.Certified past t (potential u) records ∧
      (records.map fun r => c.address r.request) = rs.map LifetimeRow.raw ∧
      (records.map fun r => r.marks.card).sum =
        ((stampedRun t u (rs.map fun r => (r.op,r.key))).map fun v => v.path.length).sum := by
  induction h generalizing t u past with
  | nil => exact ⟨[], trivial, rfl, rfl⟩
  | @cons r tail hd ht ih =>
    obtain ⟨E⟩ := encodes r (by simp)
    let v := stampedStep r.op r.key t u
    let m := E.record v.path
    have step := stampedStep_local r tail.length t u hd hkeys hv ho
    have hcard : m.marks.card = v.path.length := E.marks_card _ step.nodup step.live
    have next := E.agrees_next hg hb hd v.path step.live step.request
      (fun e he => hkeys.mem_iff.mpr ⟨e,he,rfl⟩) (fun _ => step.afterKeys.mem_iff) step.survivor
    obtain ⟨rs,hcert,haddr,hsum⟩ := ih
      (fun q hq => encodes q (List.mem_cons_of_mem _ hq))
      (t+1) v.tree (addRow past m.marks t) step.afterKeys step.valid step.older
      (addRow_historyBelow_succ hb) next
    refine ⟨m :: rs, ?_, ?_, ?_⟩
    · have record (x : Fin n) (hx : x ∈ m.marks) (hne : x ≠ m.request) :
          WeakPreviousRecord past m.request x t ∧
            (0 < colHeightBelow past x t → x ∉ m.charged → StrictPreviousRecord past m.request x t) := by
        obtain ⟨e,he,hek,ha,heq⟩ := E.marked_nonrequest hx hne step.live
        obtain ⟨heu,dom⟩ := step.dominates _ he hek
        have H := c.visible_of_dominates hg E.request_key ha heu hne
          (hd.bounds _ (Finset.mem_insert_self ..)) (hd.bounds _ (step.live _ he)) dom
        refine ⟨H.1, fun hp hn => H.2 hp (Bool.eq_false_iff.mpr ?_)⟩
        intro flag
        exact hn (heq ▸ E.charged_of_eligible he flag)
      refine ⟨fun x hx hn => (record x hx hn).1, fun x hx hn => (record x hx hn).2,
        potential v.tree, ?_, hcert⟩
      have hch := E.charged_card_le v.path
      rw [← length_filter_eligible] at hch
      exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hch _)).trans (hcard ▸ step.balance)
    · simpa only [List.map_cons, haddr, List.cons.injEq, and_true, m, DateColumns.RowEncoding.record] using E.request_address
    · simp only [List.map_cons, List.sum_cons, stampedRun]
      exact congrArg₂ (· + ·) hcard hsum

private theorem full_drain_bound {s : Finset ℤ} {rs : List LifetimeRow} (h : Labeled s rs)
    (t : BinaryTree Unit) (ht : s.card = t.numNodes) :
    ∃ records : List (MarkedRow rs.length), MarkedRow.Certified ∅ 1 0 records ∧
      records.map MarkedRow.request = h.accesses ∧
      (records.map fun r => r.marks.card).sum = cost t (rs.map LifetimeRow.op) := by
  classical
  obtain ⟨u,hshape,hlist,hv,ho,hphi⟩ := exists_initial t (s.sort (· ≤ ·)) (by simpa using ht)
  have hk : OnKeys u s := by
    refine ⟨?_, ?_⟩ <;> rw [hlist]
    · exact s.sortedLT_sort.pairwise
    · simp
  have henc (r : LifetimeRow) (hr : r ∈ rs) : Nonempty (h.dateColumns.RowEncoding r) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨h.rowEncoding ⟨i,hi⟩⟩
  obtain ⟨rows,hc,ha,hcost⟩ := records_for_labels h.dateColumns h henc 1 u ∅ hk hv ho
    (historyBelow_empty _ _) (h.dateColumns.agrees_empty _ _ _ (fun e he => by have := ho e he; omega))
  refine ⟨rows, hphi ▸ hc, ?_, ?_⟩
  · apply List.map_injective_iff.mpr h.dateColumns.ordered.injective
    rw [List.map_map]
    change rows.map (fun r => h.dateColumns.address r.request) = _
    rw [ha]
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_map]
    rw [Labeled.getElem_accesses]
    exact (h.book_request ⟨i,by simpa using hi⟩).symm
  · rw [hcost, stampedRun_cost, hshape, List.map_map]
    rfl

/-- From any initial shape, all legal pushes and pops at either end take
linear total search-path cost. A pushed root costs one, and a pop on a path
of length k costs k, including its deleted endpoint. -/
theorem exists_cost_le_mul_nodes_add_length :
    ∃ C : ℕ, ∀ (t : BinaryTree Unit) (ops : List Op), Legal t.numNodes ops →
      cost t ops ≤ C * (t.numNodes + ops.length) := by
  obtain ⟨C,hC⟩ := MarkedRow.exists_linear_cost pattern24315
  refine ⟨2*C, fun t ops hlegal => ?_⟩
  obtain ⟨s,rs,h,hcard,hops⟩ := exists_labeled_drain hlegal
  obtain ⟨rows,hcert,hraw,hcost⟩ := full_drain_bound h t hcard
  have hlen : rows.length = rs.length := by simpa using congrArg List.length hraw
  have hbound := hC rows hcert (hraw ▸ h.strictPermutation) (hraw ▸ h.avoids24315)
  rw [hcost, hops, hlen] at hbound
  have hlen' : rs.length = (drain t.numNodes ops).length := by simpa using congrArg List.length hops
  rw [hlen', length_drain hlegal] at hbound
  have hpush : pushCount ops ≤ ops.length := List.countP_le_length
  calc
    cost t ops ≤ cost t (drain t.numNodes ops) := cost_append_le _ _ _
    _ ≤ C * (t.numNodes + 2 * pushCount ops) := hbound
    _ ≤ C * (2 * (t.numNodes + ops.length)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- The same uniform linear estimate for the elementary rotations of the execution. -/
theorem exists_rotationCount_le_mul_nodes_add_length :
    ∃ C : ℕ, ∀ (t : BinaryTree Unit) (ops : List Op), Legal t.numNodes ops →
      rotationCount t ops ≤ C * (t.numNodes + ops.length) := by
  obtain ⟨C,hC⟩ := exists_cost_le_mul_nodes_add_length
  exact ⟨C, fun t ops h => (rotationCount_le_cost t ops).trans (hC t ops h)⟩

end DynamicallySuboptimal.Deque.Splay
