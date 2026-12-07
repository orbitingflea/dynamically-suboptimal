import DynamicallySuboptimal.Splay.DateBlocks
import DynamicallySuboptimal.Splay.SplayAccounting
import DynamicallySuboptimal.PatternAvoidance.StrictGroups

/-! Search-path visibility for a tree ordered by key and heap-ordered by last access.
The keys on the interval from the request to a path parent belong to its search-side child,
apart from the parent itself. A strict date drop at that edge therefore gives a strict record. -/

namespace DynamicallySuboptimal.Traversal.Splay

open BST Snapshot

variable {n : ℕ}

/-- The tree contains every ambient key between any two of its keys. -/
def ClosedInterval (t : BinaryTree (Fin n)) := ∀ a ∈ t, ∀ b ∈ t, ∀ y,
  keyBetween a b y → y ∈ t

private theorem left_of_lt {p y : Fin n} {l r : BinaryTree (Fin n)} (ho : IsBST (.node p l r))
    (hy : y ∈ BinaryTree.node p l r) (hlt : y < p) : y ∈ l := by
  rcases mem_node_iff.mp hy with h | rfl | h
  · exact h
  · exact (lt_irrefl _ hlt).elim
  · exact (asymm hlt (ho.root_lt_of_mem_right h)).elim

private theorem right_of_gt {p y : Fin n} {l r : BinaryTree (Fin n)} (ho : IsBST (.node p l r))
    (hy : y ∈ BinaryTree.node p l r) (hlt : p < y) : y ∈ r := by
  rcases mem_node_iff.mp hy with h | rfl | h
  · exact (asymm hlt (ho.lt_root_of_mem_left h)).elim
  · exact (lt_irrefl _ hlt).elim
  · exact h

theorem ClosedInterval.left {p : Fin n} {l r : BinaryTree (Fin n)} (hc : ClosedInterval (.node p l r))
    (ho : IsBST (.node p l r)) : ClosedInterval l := by
  intro a ha b hb z hz
  have hm := hc a (mem_node_iff.mpr (Or.inl ha)) b (mem_node_iff.mpr (Or.inl hb)) z hz
  exact left_of_lt ho hm (hz.2.trans_lt (max_lt (ho.lt_root_of_mem_left ha)
    (ho.lt_root_of_mem_left hb)))

theorem ClosedInterval.right {p : Fin n} {l r : BinaryTree (Fin n)} (hc : ClosedInterval (.node p l r))
    (ho : IsBST (.node p l r)) : ClosedInterval r := by
  intro a ha b hb z hz
  have hm := hc a (mem_node_iff.mpr (Or.inr (Or.inr ha))) b
    (mem_node_iff.mpr (Or.inr (Or.inr hb))) z hz
  exact right_of_gt ho hm ((lt_min (ho.root_lt_of_mem_right ha)
    (ho.root_lt_of_mem_right hb)).trans_le hz.1)

private structure Context (G : History n) (time : ℤ) (t : BinaryTree (Entry (Fin n))) : Prop where
  ordered : IsBST (t.map Entry.key)
  closed : ClosedInterval (t.map Entry.key)
  valid : Valid t
  dates : ∀ e ∈ t, (e.date : ℤ) = colHeightBelow G e.key time

variable {G : History n} {time : ℤ} {p c : Entry (Fin n)} {l r : BinaryTree (Entry (Fin n))}

private theorem Context.left (h : Context G time (.node p l r)) : Context G time l :=
  ⟨h.ordered.left, h.closed.left h.ordered, h.valid.1, fun e he => h.dates e (mem_node_iff.mpr (Or.inl he))⟩

private theorem Context.right (h : Context G time (.node p l r)) : Context G time r :=
  ⟨h.ordered.right, h.closed.right h.ordered, h.valid.2.1, fun e he => h.dates e (mem_node_iff.mpr (Or.inr (Or.inr he)))⟩

private theorem projected_mem {t : BinaryTree (Entry (Fin n))} {y : Fin n} :
    y ∈ t.map Entry.key ↔ ∃ e ∈ t, e.key = y := by
  change y ∈ inorder _ ↔ _
  rw [Deque.Splay.inorder_map, List.mem_map]
  rfl

private theorem key_mem_fill (f : Frame (Entry (Fin n))) {t : BinaryTree (Entry (Fin n))}
    {x : Fin n} (hx : x ∈ t.map Entry.key) : x ∈ (f.fill t).map Entry.key := by
  rcases f with ⟨d,p,o⟩
  cases d <;> simp [Frame.fill, BinaryTree.map, hx]

private theorem ray_in_child (f : Frame (Entry (Fin n))) {t : BinaryTree (Entry (Fin n))}
    (h : Context G time (f.fill t)) {x : Fin n} (hx : x ∈ t.map Entry.key) :
    x ≠ f.entry.key ∧ ∀ z, keyBetween x f.entry.key z → z ≠ f.entry.key →
      z ∈ t.map Entry.key := by
  rcases f with ⟨d,p,o⟩
  cases d
  · change Context G time (.node p o t) at h
    have hg : p.key < x := h.ordered.root_lt_of_mem_right hx
    refine ⟨hg.ne', fun z hz hn => ?_⟩
    have hm := h.closed x (mem_node_iff.mpr (Or.inr (Or.inr hx))) p.key
      (mem_node_iff.mpr (Or.inr (Or.inl rfl))) z hz
    exact right_of_gt h.ordered hm (lt_of_le_of_ne
      (by simpa only [min_eq_right hg.le] using hz.1) hn.symm)
  · change Context G time (.node p t o) at h
    have hg : x < p.key := h.ordered.lt_root_of_mem_left hx
    refine ⟨hg.ne, fun z hz hn => ?_⟩
    have hm := h.closed x (mem_node_iff.mpr (Or.inl hx)) p.key
      (mem_node_iff.mpr (Or.inr (Or.inl rfl))) z hz
    exact left_of_lt h.ordered hm (lt_of_le_of_ne
      (by simpa only [max_eq_right hg.le] using hz.2) hn)

private theorem child_data (f : Frame (Entry (Fin n))) {t : BinaryTree (Entry (Fin n))}
    (h : Context G time (f.fill t)) : Context G time t ∧ Child f.entry f.dir t ∧
      (f.entry.date : ℤ) = colHeightBelow G f.entry.key time := by
  rcases f with ⟨d,p,o⟩
  cases d
  · change Context G time (.node p o t) at h
    exact ⟨h.right, h.valid.2.2.2, h.dates p (mem_node_iff.mpr (Or.inr (Or.inl rfl)))⟩
  · change Context G time (.node p t o) at h
    exact ⟨h.left, h.valid.2.2.1, h.dates p (mem_node_iff.mpr (Or.inr (Or.inl rfl)))⟩

private theorem at_edge (f : Frame (Entry (Fin n)))
    (h : Context G time (f.fill (.node c l r))) {x : Fin n}
    (hx : x ∈ (BinaryTree.node c l r).map Entry.key) :
    WeakPreviousRecord G x f.entry.key time ∧
    (0 < f.entry.date → (f.entry.role = .leaf ∨ c.date < f.entry.date) →
      StrictPreviousRecord G x f.entry.key time) := by
  obtain ⟨hn, ray⟩ := ray_in_child f h hx
  obtain ⟨inner, edge, hd⟩ := child_data f h
  constructor
  · intro z hz
    by_cases he : z = f.entry.key
    · exact he ▸ le_rfl
    obtain ⟨e, hm, rfl⟩ := projected_mem.mp (ray z hz he)
    rw [← inner.dates e hm, ← hd]
    exact_mod_cast valid_child_dominates inner.valid edge e hm
  · intro hp cause
    refine ⟨hn.symm, by rw [← hd]; exact_mod_cast hp, ?_⟩
    intro z hz he
    obtain ⟨e, hm, rfl⟩ := projected_mem.mp (ray z hz he)
    rw [← inner.dates e hm, ← hd]
    suffices lt : e.date < f.entry.date by exact_mod_cast lt
    rcases cause with role | drop
    · refine lt_of_le_of_ne (valid_child_dominates inner.valid edge e hm) (fun eq => ?_)
      have eligible := valid_child_tie inner.valid edge hm hp eq
      simp [Entry.eligible, role, Role.eligible] at eligible
    · apply lt_of_le_of_lt _ drop
      rcases mem_node_iff.mp hm with hl | rfl | hr
      · exact valid_child_dominates inner.valid.1 inner.valid.2.2.1 e hl
      · rfl
      · exact valid_child_dominates inner.valid.2.1 inner.valid.2.2.2 e hr

private theorem frames_records {x : Fin n} (c : Entry (Fin n)) (l r : BinaryTree (Entry (Fin n)))
    (fs : List (Frame (Entry (Fin n)))) (h : Context G time (plug (.node c l r) fs))
    (hx : x ∈ (BinaryTree.node c l r).map Entry.key) :
    (∀ e ∈ fs.map Frame.entry, WeakPreviousRecord G x e.key time ∧
      (0 < e.date → e.role = .leaf → StrictPreviousRecord G x e.key time)) ∧
    (∀ e ∈ boundaries c fs, e.date = 0 ∨ StrictPreviousRecord G x e.key time) := by
  induction fs generalizing c l r with
  | nil => simp [boundaries]
  | cons f fs ih =>
    have localCtx := (plug_descendants (Context G time) Context.left Context.right
      (f.fill (.node c l r)) fs h).1
    obtain ⟨weak, strict⟩ := at_edge f localCtx hx
    have outer := key_mem_fill f hx
    have tail : (∀ e ∈ fs.map Frame.entry, WeakPreviousRecord G x e.key time ∧
        (0 < e.date → e.role = .leaf → StrictPreviousRecord G x e.key time)) ∧
        (∀ e ∈ boundaries f.entry fs, e.date = 0 ∨ StrictPreviousRecord G x e.key time) := by
      rcases f with ⟨d,p,o⟩
      cases d <;> exact ih _ _ _ h outer
    refine ⟨?_, ?_⟩
    · simpa only [List.map_cons, List.mem_cons, forall_eq_or_imp] using
        And.intro (And.intro weak (fun hp hr => strict hp (Or.inl hr))) tail.1
    · intro e he
      rw [boundaries] at he
      split at he
      · rcases List.mem_cons.mp he with rfl | hm
        · by_cases hz : f.entry.date = 0
          · exact Or.inl hz
          · exact Or.inr (strict (Nat.pos_of_ne_zero hz) (Or.inr (‹_ ∨ _›.resolve_right hz)))
        · exact tail.2 e hm
      · exact tail.2 e he

/-- Every nonrequest path key is a weak record. A positive leaf is a strict record.
A parent which starts a new date above its path child is either undated or a strict record. -/
theorem locate_visibility_of_closed (t : BinaryTree (Entry (Fin n))) (x : Fin n) {s : Spine (Entry (Fin n))}
    (ho : IsBST (t.map Entry.key)) (hc : ClosedInterval (t.map Entry.key)) (hv : Valid t)
    (hd : ∀ e ∈ t, (e.date : ℤ) = colHeightBelow G e.key time)
    (hs : locate Entry.key x [] t = some s) :
    (∀ e ∈ s.path, e.key ≠ x → WeakPreviousRecord G x e.key time ∧
      (0 < e.date → e.role = .leaf → StrictPreviousRecord G x e.key time)) ∧
    (∀ e ∈ boundaries s.focus s.frames, e.date = 0 ∨ StrictPreviousRecord G x e.key time) := by
  have root : Context G time t := ⟨ho, hc, hv, hd⟩
  have he := locate_before Entry.key x [] t hs
  change s.before = t at he
  have eq := locate_focus Entry.key x [] t hs
  have hf : x ∈ (BinaryTree.node s.focus s.left s.right).map Entry.key :=
    mem_node_iff.mpr (Or.inr (Or.inl eq.symm))
  obtain ⟨records, bounds⟩ := frames_records s.focus s.left s.right s.frames (he.symm ▸ root) hf
  refine ⟨?_, bounds⟩
  intro e hm hn
  rcases List.mem_cons.mp hm with rfl | hm
  · exact (hn eq).elim
  · exact records e hm

end DynamicallySuboptimal.Traversal.Splay
