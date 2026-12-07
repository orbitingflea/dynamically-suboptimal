import DynamicallySuboptimal.Splay.SplayVisibility
import DynamicallySuboptimal.Splay.SplayCounting
import DynamicallySuboptimal.Splay.SplayRow

/-! Geometry and paying marks of the actual search row. -/

namespace DynamicallySuboptimal.Traversal.Splay

open Snapshot BST

theorem search_step_facts_of_closed {n now : ℕ} {past : History n} {t : BinaryTree (Entry (Fin n))}
    {x : Fin n} {s : Spine (Entry (Fin n))}
    (ht : IsBST (t.map Entry.key)) (hc : ClosedInterval (t.map Entry.key)) (hv : Valid t)
    (hd : ∀ e ∈ t, (e.date : ℤ) = colHeightBelow past e.key now)
    (hl : locate Entry.key x [] t = some s) : RowFacts past now (markedSearchRow s) := by
  have focus := locate_focus Entry.key x [] t hl
  have vis := locate_visibility_of_closed t x ht hc hv hd hl
  have before : s.before = t := locate_before Entry.key x [] t hl
  have ep (e : Entry (Fin n)) (he : e ∈ s.path) : e ∈ t := by
    rw [← before]
    change e ∈ inorder s.before
    exact s.inorder_perm_path_offPath.mem_iff.mpr (List.mem_append_left _ he)
  change (∀ y ∈ (s.path.map Entry.key).toFinset, y ≠ s.focus.key →
      WeakPreviousRecord past s.focus.key y now) ∧ _
  rw [focus]
  constructor
  · intro y hy h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact (vis.1 e he h).1
  · intro y hy
    change y ∈ (_ : Finset (Fin n)) ∪ _ at hy
    have conclude (e : Entry (Fin n)) (he : e ∈ s.path)
        (pay : e.key = x ∨ e.date = 0 ∨ StrictPreviousRecord past x e.key now) :
        e.key ∈ (markedSearchRow s).marks ∧
          (e.key = (markedSearchRow s).request ∨ colHeightBelow past e.key now = 0 ∨
            StrictPreviousRecord past (markedSearchRow s).request e.key now) := by
      refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, he, rfl⟩), ?_⟩
      change e.key = s.focus.key ∨ _ ∨ StrictPreviousRecord past s.focus.key e.key now
      rw [focus, ← hd e (ep e he)]
      simpa only [Nat.cast_eq_zero] using pay
    rcases Finset.mem_union.mp hy with hb | hi
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact conclude e ((boundaries_path s).subset he) (Or.inr (vis.2 e he))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      obtain ⟨he, hf⟩ := List.mem_filter.mp he
      apply conclude e he
      by_cases hx : e.key = x
      · exact Or.inl hx
      by_cases hz : e.date = 0
      · exact Or.inr (Or.inl hz)
      have leaf : e.role = .leaf := by
        cases h : e.role <;> simp_all [Entry.eligible, Role.eligible]
      exact Or.inr (Or.inr ((vis.1 e he hx).2 (by omega) leaf))

theorem search_step_facts {n now : ℕ} {past : History n} {t : BinaryTree (Entry (Fin n))}
    {x : Fin n} {s : Spine (Entry (Fin n))}
    (ht : inorder (t.map Entry.key) = List.finRange n) (hv : Valid t)
    (hd : ∀ e ∈ t, (e.date : ℤ) = colHeightBelow past e.key now)
    (hl : locate Entry.key x [] t = some s) : RowFacts past now (markedSearchRow s) :=
  search_step_facts_of_closed (BSTree.mk _ ht).isBST (fun _ _ _ _ y _ => (BSTree.mk _ ht).mem y) hv hd hl

end DynamicallySuboptimal.Traversal.Splay
