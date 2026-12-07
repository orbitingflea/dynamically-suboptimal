import DynamicallySuboptimal.Split.SplayTheorem

/-! Count the elementary rotations performed by each split in chronological order. -/

namespace DynamicallySuboptimal.Split.Splay

open BST Snapshot DynamicallySuboptimal.Geometry Deque Traversal.Splay

variable {n : ℕ}

/-- Use the children returned by the bottom-up rotation algorithm and charge its
own rotation counter. -/
def rotationOp (t : BinaryTree (Fin n)) (x : Fin n) : BinaryTree (Fin n) × BinaryTree (Fin n) × ℕ :=
  splitWithCost (fun _ rotations => rotations) t x

def rotationCost (T : BSTree n) (xs : List (Fin n)) : ℕ :=
  (Forest.run rotationOp (.component T.tree) xs).2

private theorem local_rotation_count {t l r : BinaryTree (Fin n)} {x : Fin n} {c : ℕ}
    (ht : IsBST t) (hx : x ∈ t) (out : op t x = (l, r, c)) :
    ∃ k, rotationOp t x = (l, r, k) ∧ c = k + 1 := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((searchPath?_isSome_iff_mem ht x).2 hx)
  have hh := locate_searchPath id x [] t
  have hmap : ∀ u : BinaryTree (Fin n), u.map id = u := by
    intro u
    induction u with
    | nil => rfl
    | node a l r hl hr => exact congrArg₂ (BinaryTree.node a) hl hr
  rw [hmap t, hp] at hh
  cases hl : locate id x [] t with
  | none => simp [hl] at hh
  | some s =>
    obtain ⟨l', r', shape⟩ := rebuild_root (fun _ => id) s.focus s.left s.right s.frames
    change s.after = .node s.focus l' r' at shape
    simp only [op, splitWithCost, hl, Spine.rotations_eq_after, shape, Prod.mk.injEq] at out
    obtain ⟨rfl, rfl, rfl⟩ := out
    refine ⟨s.path.length - 1, ?_, ?_⟩
    · simp [rotationOp, splitWithCost, hl, Spine.rotations_eq_after, shape]
    · simp [Spine.path]

private theorem filter_lengths (p : Fin n) (xs : List (Fin n)) (hd : p ∉ xs) :
    (xs.filter (· < p)).length + (xs.filter (p < ·)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h := ih (fun hp => hd (List.mem_cons_of_mem _ hp))
    rcases lt_trichotomy a p with ap | rfl | pa
    · simp [ap, not_lt_of_gt ap]; omega
    · exact (hd List.mem_cons_self).elim
    · simp [pa, not_lt_of_gt pa]; omega

private theorem run_cost_eq {H : History n} {now : ℕ} {dom : Fin n → Prop}
    (t : BinaryTree (Entry (Fin n))) (xs : List (Fin n))
    (well : Component H now dom t) (hb : HistoryBelow H now)
    (nd : xs.Nodup) (inside : ∀ y ∈ xs, dom y) :
    (Forest.run op (.component (t.map Entry.key)) xs).2 =
      (Forest.run rotationOp (.component (t.map Entry.key)) xs).2 + xs.length := by
  fun_induction splitTree xs generalizing H now dom t with
  | case1 => rfl
  | case2 p xs ihl ihr =>
    have hp := inside p List.mem_cons_self
    obtain ⟨row, l, r, _, _, hout, _, _, vl, vr⟩ := well.step hb hp
    obtain ⟨k, hrot, count⟩ := local_rotation_count well.ordered ((well.keys _).mpr hp) hout
    obtain ⟨hn, nd⟩ := List.nodup_cons.mp nd
    have nextClock := addRow_historyBelow_succ hb (touched := row.marks)
    have left := ihl l vl nextClock (nd.filter _) (fun y hy =>
      ⟨inside _ (List.mem_cons_of_mem _ (List.mem_filter.mp hy).1), by simpa using (List.mem_filter.mp hy).2⟩)
    have right := ihr r vr nextClock (nd.filter _) (fun y hy =>
      ⟨inside _ (List.mem_cons_of_mem _ (List.mem_filter.mp hy).1), by simpa using (List.mem_filter.mp hy).2⟩)
    have lengths := filter_lengths p xs hn
    simp only [Forest.run_component_cons, hout, hrot, List.length_cons]
    omega

/-- Every successful split visits its pivot and rotates once for every other
vertex of its search path. Both costs run the same chronological splits. -/
theorem cost_eq_rotations_add_length (T : BSTree n) (xs : List (Fin n)) (nd : xs.Nodup) :
    cost T xs = rotationCost T xs + xs.length := by
  have cert := run_cost_eq _ xs (Component.initial T) (historyBelow_empty _ _)
    nd (fun _ _ => trivial)
  simpa only [initial_erase, cost, rotationCost] using cert

end DynamicallySuboptimal.Split.Splay
