import DynamicallySuboptimal.Deque.SplayPath

/-! A stamped deletion changes the date exactly on the surviving visited keys. -/

namespace DynamicallySuboptimal.Deque.Splay

open DynamicallySuboptimal.BST

variable {α : Type*}

private def frameOff : List (Frame α) → List α
  | [] => []
  | (_,r) :: fs => inorder r ++ frameOff fs

private theorem swap_blocks (u v w : List α) :
    (u ++ v ++ w).Perm (v ++ u ++ w) := List.perm_append_comm.append_right w

private theorem frameKeys_perm (fs : List (Frame α)) :
    (frameKeys fs).Perm (fs.map Prod.fst ++ frameOff fs) := by
  induction fs with
  | nil => exact .nil
  | cons fr fs ih =>
    rcases fr with ⟨a,r⟩
    apply List.Perm.cons a
    apply (ih.append_left (inorder r)).trans
    simpa [List.append_assoc, frameOff] using swap_blocks (inorder r) (fs.map Prod.fst) (frameOff fs)

/-- Vertices omitted by the left endpoint access, in the order of their
hanging subtrees along the path. -/
def MinSpine.offPath (s : MinSpine α) : List α := inorder s.right ++ frameOff s.frames

theorem MinSpine.inorder_perm_path_offPath (s : MinSpine α) :
    (inorder s.before).Perm (s.path ++ s.offPath) := by
  unfold MinSpine.before MinSpine.path MinSpine.offPath
  rw [inorder_plug]
  apply List.Perm.cons s.endpoint
  apply ((frameKeys_perm s.frames).append_left (inorder s.right)).trans
  simpa [List.append_assoc] using
    swap_blocks (inorder s.right) (s.frames.map Prod.fst) (frameOff s.frames)

/-- On a tree with distinct projected keys, the projection of the visited
path has no repeated keys. -/
theorem MinSpine.nodup_path {β : Type*} (s : MinSpine α) (f : α → β)
    (h : ((inorder s.before).map f).Nodup) : (s.path.map f).Nodup := by
  have hn := (s.inorder_perm_path_offPath.map f).nodup_iff.mp h
  rw [List.map_append, List.nodup_append] at hn
  exact hn.1

private theorem mem_rebuild_source (p g : α → α) (t : BinaryTree α) (fs : List (Frame α)) {v : α}
    (hv : v ∈ rebuild p g t fs) :
    v ∈ t ∨ v ∈ frameOff fs ∨ ∃ a ∈ fs.map Prod.fst, v = p a ∨ v = g a := by
  induction t, fs using rebuild.induct p g with
  | case1 t => exact Or.inl hv
  | case2 t a r =>
    change v ∈ BinaryTree.node (p a) t r at hv
    rcases mem_node_iff.mp hv with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨a, by simp, Or.inl h⟩)
    · exact Or.inr (Or.inl (by simp [frameOff, show v ∈ inorder r from h]))
  | case3 t a r b s fs ih =>
    rcases ih hv with h | h | ⟨u, hu, h⟩
    · rcases mem_node_iff.mp h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨a, by simp, Or.inl h⟩)
      · rcases mem_node_iff.mp h with h | h | h
        · exact Or.inr (Or.inl (by simp [frameOff, show v ∈ inorder r from h]))
        · exact Or.inr (Or.inr ⟨b, by simp, Or.inr h⟩)
        · exact Or.inr (Or.inl (by simp [frameOff, show v ∈ inorder s from h]))
    · exact Or.inr (Or.inl (by simp [frameOff, h]))
    · exact Or.inr (Or.inr ⟨u, by simp [hu], h⟩)

/-- The old vertex of each surviving key can be recovered by its key.
Precisely the visited keys have their date replaced by the current time. -/
theorem MinSpine.survivor_date [DecidableEq α] (s : MinSpine (Entry α)) (now : ℕ)
    (hn : ((inorder s.before).map Entry.key).Nodup) {v : Entry α}
    (hv : v ∈ s.stampedAfter now) :
    ∃ z ∈ s.before, z.key = v.key ∧
      v.date = if v.key ∈ s.path.map Entry.key then now else z.date := by
  have hperm := s.inorder_perm_path_offPath
  have hnd := (hperm.map Entry.key).nodup_iff.mp hn
  rw [List.map_append, List.nodup_append] at hnd
  have hoff (h : v ∈ s.offPath) : ∃ z ∈ s.before, z.key = v.key ∧
      v.date = if v.key ∈ s.path.map Entry.key then now else z.date := by
    have hnot : v.key ∉ s.path.map Entry.key := fun hk =>
      hnd.2.2 _ hk _ (List.mem_map_of_mem h) rfl
    exact ⟨v, hperm.mem_iff.mpr (List.mem_append_right _ h), rfl, by simp [hnot]⟩
  rcases mem_rebuild_source _ _ _ _ hv with h | h | ⟨u, hu, h⟩
  · exact hoff (List.mem_append_left _ h)
  · exact hoff (List.mem_append_right _ h)
  · have hu' : u ∈ s.path := List.mem_cons_of_mem _ hu
    have hz : u ∈ s.before := hperm.mem_iff.mpr (List.mem_append_left _ hu')
    have hk := List.mem_map_of_mem (f := Entry.key) hu'
    rcases h with rfl | rfl <;> exact ⟨u, hz, rfl, ite_eq_left hk |>.symm⟩

end DynamicallySuboptimal.Deque.Splay
