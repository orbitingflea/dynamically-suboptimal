import DynamicallySuboptimal.Splay.SplayInvariant
import Mathlib.Algebra.Order.Group.Multiset

/-! # Flags and dates consumed by a bottom-up splay search -/

namespace DynamicallySuboptimal.Traversal.Splay

open DynamicallySuboptimal.BST

variable {α β : Type*}

def potential : BinaryTree (Entry α) → ℕ
  | .nil => 0
  | .node a l r => a.eligible.toNat + potential l + potential r

def pathFlags (p : List (Entry α)) : ℕ := (p.map fun e => e.eligible.toNat).sum

@[simp] theorem potential_initial (t : BinaryTree α) : potential (initial t) = 0 := by
  induction t with
  | nil => rfl
  | node a l r hl hr =>
    change (⟨a,0,.leaf⟩ : Entry α).eligible.toNat + potential (initial l) + potential (initial r) = 0
    simp [hl,hr,Entry.eligible,Role.eligible]

private def offPotential (fs : List (Frame (Entry α))) :=
  (fs.map fun f => potential f.other).sum

private theorem plug_potential (t : BinaryTree (Entry α)) (fs : List (Frame (Entry α))) :
    potential (plug t fs) = potential t + pathFlags (fs.map Frame.entry) + offPotential fs := by
  induction fs generalizing t with
  | nil => simp [plug,pathFlags,offPotential]
  | cons f fs ih =>
    rcases f with ⟨dir,a,b⟩
    cases dir <;> simp [plug,ih,Frame.fill,potential,pathFlags,offPotential] <;> omega

private theorem rebuild_potential (now : ℕ) (x : Entry α) (l r : BinaryTree (Entry α))
    (fs : List (Frame (Entry α))) :
    potential (rebuild (Entry.stamp now) x l r fs) =
      potential l + potential r + offPotential fs + (fs.length + 1) / 2 + zigzags fs + 1 := by
  induction l, r, fs using rebuild.induct (Entry.stamp now) <;>
    simp_all [rebuild, potential, Entry.stamp, Entry.eligible, zigzags, offPotential, Role.eligible] <;> omega

/-- Each zig-zig pair supplies one ineligible fresh flag. -/
theorem Spine.potential_balance (s : Spine (Entry α)) (now : ℕ) :
    potential (s.stampedAfter now) + pathFlags s.path =
      potential s.before + s.path.length / 2 + s.zigzags + 1 := by
  simp [Spine.stampedAfter, Spine.before, Spine.path, Spine.zigzags, rebuild_potential, plug_potential,
    potential, pathFlags]
  omega

private def frameOff (fs : List (Frame α)) := fs.flatMap (fun f => inorder f.other)

def Spine.offPath (s : Spine α) := inorder s.left ++ inorder s.right ++ frameOff s.frames

private theorem plug_multiset (t : BinaryTree α) (fs : List (Frame α)) :
    (↑(inorder (plug t fs)) : Multiset α) =
      ↑(inorder t) + ↑(fs.map Frame.entry) + ↑(frameOff fs) := by
  induction fs generalizing t with
  | nil => simp [plug,frameOff]
  | cons f fs ih =>
    rcases f with ⟨d,a,b⟩
    cases d <;>
      simp only [plug, ih, Frame.fill, Bool.false_eq_true, ite_false, ite_true, inorder_node,
        frameOff, List.map_cons, List.flatMap_cons, ← Multiset.coe_add, ← Multiset.cons_coe,
        ← Multiset.singleton_add] <;> ac_rfl

theorem Spine.inorder_perm_path_offPath (s : Spine α) : (inorder s.before).Perm (s.path ++ s.offPath) := by
  apply Multiset.coe_eq_coe.mp
  simp only [Spine.before,Spine.path,Spine.offPath,plug_multiset,inorder_node,← Multiset.coe_add,
    ← Multiset.cons_coe, ← Multiset.singleton_add]
  ac_rfl

theorem Spine.nodup_path (s : Spine α) (f : α → β) (hn : ((inorder s.before).map f).Nodup) :
    (s.path.map f).Nodup := by
  have h := (s.inorder_perm_path_offPath.map f).nodup_iff.mp hn
  rw [List.map_append,List.nodup_append] at h
  exact h.1

private theorem inorder_mem_iff {v : α} {t : BinaryTree α} : v ∈ inorder t ↔ v ∈ t := Iff.rfl

private theorem rebuild_source (stamp : Role → α → α) (x : α) (l r : BinaryTree α)
    (fs : List (Frame α)) {v : α} (hv : v ∈ rebuild stamp x l r fs) :
    v ∈ l ∨ v ∈ r ∨ v ∈ frameOff fs ∨
      ∃ y ∈ x :: fs.map Frame.entry, ∃ tag, v = stamp tag y := by
  induction l, r, fs using rebuild.induct stamp <;>
    simp only [rebuild, mem_node_iff] at hv <;>
    simp only [List.map_cons, List.mem_cons, frameOff, List.flatMap_cons, List.mem_append,
      List.flatMap_nil, List.map_nil, List.mem_nil_iff, or_false, false_or, inorder_mem_iff] at * <;>
    first
    | (rename_i ih; have u := ih hv; simp only [mem_node_iff] at u; grind only)
    | grind only

theorem Spine.survivor_date [DecidableEq α] (s : Spine (Entry α)) (now : ℕ)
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
  rcases rebuild_source _ _ _ _ _ hv with h | h | h | ⟨u,hu,tag,rfl⟩
  · exact hoff (List.mem_append_left _ (List.mem_append_left _ h))
  · exact hoff (List.mem_append_left _ (List.mem_append_right _ h))
  · exact hoff (List.mem_append_right _ h)
  · exact ⟨u, hperm.mem_iff.mpr (List.mem_append_left _ hu), rfl,
      (ite_eq_left (List.mem_map_of_mem (f := Entry.key) hu)).symm⟩

end DynamicallySuboptimal.Traversal.Splay
