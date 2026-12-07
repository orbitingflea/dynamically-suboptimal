import DynamicallySuboptimal.Deque.SplayRun

/-! Initial labelling and local invariants along genuine bottom-up splay runs. -/

namespace DynamicallySuboptimal.Deque.Splay

open DynamicallySuboptimal.BST

variable {α : Type*}

/-- Assign an arbitrary list to the inorder positions of any initial shape. -/
theorem exists_tree_of_inorder (t : BinaryTree Unit) (xs : List α) (hlen : xs.length = t.numNodes) :
    ∃ u : BinaryTree α, shape u = t ∧ inorder u = xs := by
  induction t generalizing xs with
  | nil => exact ⟨.nil, rfl, (List.length_eq_zero_iff.mp hlen).symm⟩
  | node a l r hl hr =>
    cases a
    have hlen' : xs.length = l.numNodes + r.numNodes + 1 := hlen
    have hs : (xs.drop l.numNodes).length = r.numNodes + 1 := by
      rw [List.length_drop, hlen']
      omega
    cases he : xs.drop l.numNodes with
    | nil => simp [he] at hs
    | cons b rest =>
      have hrest : rest.length = r.numNodes := by simpa [he] using hs
      have htake : (xs.take l.numNodes).length = l.numNodes := by
        simp only [List.length_take, hlen']
        omega
      obtain ⟨lt, hlt, hil⟩ := hl _ htake
      obtain ⟨rt, hrt, hir⟩ := hr _ hrest
      refine ⟨.node b lt rt, ?_, ?_⟩
      · change (.node () (shape lt) (shape rt) : BinaryTree Unit) = _
        rw [hlt, hrt]
      · rw [inorder_node, hil, hir, ← he, List.take_append_drop]

private def initialEntry (a : α) : Entry α := ⟨a,0,false⟩

private theorem initial_properties (t : BinaryTree α) :
    Valid (t.map initialEntry) ∧ Older 1 (t.map initialEntry) ∧ potential (t.map initialEntry) = 0 := by
  induction t with
  | nil => exact ⟨trivial, by simp [Older, BinaryTree.map], rfl⟩
  | node a l r hl hr =>
    refine ⟨⟨hl.1, hr.1, ?_⟩, older_node_iff.mpr ⟨Nat.zero_lt_one,hl.2.1,hr.2.1⟩, ?_⟩
    · rintro z (hz | hz)
      · exact ⟨by have := hl.2.1 _ hz; change _ ≤ 0; omega, by simp [initialEntry]⟩
      · exact ⟨by have := hr.2.1 _ hz; change _ ≤ 0; omega, by simp [initialEntry]⟩
    · simp [BinaryTree.map, potential, initialEntry, hl.2.2, hr.2.2]

theorem exists_initial (t : BinaryTree Unit) (xs : List α) (hsize : xs.length = t.numNodes) :
    ∃ u : BinaryTree (Entry α), shape u = t ∧ (inorder u).map Entry.key = xs ∧
      Valid u ∧ Older 1 u ∧ potential u = 0 := by
  obtain ⟨u, hu, hi⟩ := exists_tree_of_inorder t xs hsize
  refine ⟨u.map initialEntry, ?_, ?_, initial_properties u⟩
  · simpa [shape] using hu
  · simpa [List.map_map, initialEntry, Function.comp_def] using hi

theorem MinSpine.before_eq_orient {op : Op} {t : BinaryTree α} {s : MinSpine α}
    (hs : locateMin [] (orient op.isMin t) = some s) : s.before = orient op.isMin t := by
  simpa [plug] using locateMin_before _ _ hs

private theorem valid_push (fresh : α) (now : ℕ) (t : BinaryTree (Entry α))
    (hv : Valid t) (ht : Older now t) :
    Valid (.node (⟨fresh,now,false⟩ : Entry α) .nil t) ∧
    Older (now+1) (.node (⟨fresh,now,false⟩ : Entry α) .nil t) := by
  refine ⟨⟨trivial, hv, ?_⟩, older_node_iff.mpr ⟨Nat.lt_succ_self _, by simp [Older], older_mono ht (by omega)⟩⟩
  rintro z (hz | hz)
  · exact (not_mem_nil _ hz).elim
  · exact ⟨(ht z hz).le, fun _ he => ((ht z hz).ne he).elim⟩

theorem stampedStep_valid (op : Op) (key : α) (now : ℕ) (t : BinaryTree (Entry α))
    (hv : Valid t) (ht : Older now t) :
    Valid (stampedStep op key now t).tree ∧ Older (now+1) (stampedStep op key now t).tree := by
  cases hp : op.isPush with
  | true =>
    rw [stampedStep_push op key now t hp]
    simp only [valid_orient, older_orient]
    exact valid_push _ _ _ ((valid_orient ..).2 hv) ((older_orient ..).2 ht)
  | false =>
    cases hs : locateMin [] (orient op.isMin t) with
    | none => simpa [stampedStep, stepWith, hp, hs] using And.intro hv (older_mono ht (Nat.le_succ now))
    | some s =>
      rw [stampedStep_pop op key now t hp hs]
      simp only [valid_orient, older_orient]
      apply s.valid_stampedAfter
      · simpa [MinSpine.before_eq_orient hs] using hv
      · simpa [MinSpine.before_eq_orient hs] using ht

/-- Local accounting, for every operation and initial tree. -/
theorem stampedStep_balance (op : Op) (key : α) (now : ℕ) (t : BinaryTree (Entry α)) :
    let v := stampedStep op key now t
    2 * ((v.path.filter Entry.eligible).length + potential v.tree) ≤
      v.path.length + 2 * potential t := by
  dsimp only
  cases hp : op.isPush with
  | true => simp [stampedStep_push _ _ _ _ hp, potential]
  | false =>
    cases hs : locateMin [] (orient op.isMin t) with
    | none => simp [stampedStep, stepWith, hp, hs]
    | some s =>
      rw [stampedStep_pop op key now t hp hs]
      simp only [potential_orient, length_filter_eligible]
      have hh := s.potential_balance now
      rw [MinSpine.before_eq_orient hs, potential_orient] at hh
      omega

end DynamicallySuboptimal.Deque.Splay
