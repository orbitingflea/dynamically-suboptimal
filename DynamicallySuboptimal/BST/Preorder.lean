import DynamicallySuboptimal.BST.Tree
import DynamicallySuboptimal.Geometry.Grid

/-!
# BST Preorder Traversals and 231-Avoidance

Every preorder traversal of a binary search tree avoids the permutation pattern `231`.
-/

namespace DynamicallySuboptimal.Snapshot

/-- A list avoids `231` if there are no indices `i < j < k` with `xs[k] < xs[i] < xs[j]`. -/
def Avoids231 {α : Type*} [LT α] (accesses : List α) : Prop :=
  ∀ ⦃i j k : ℕ⦄ (hi : i < accesses.length) (hj : j < accesses.length) (hk : k < accesses.length),
    i < j → j < k → ¬ (accesses[k]'hk < accesses[i]'hi ∧ accesses[i]'hi < accesses[j]'hj)

/-- Preorder traversal of a binary tree (`root`, then left subtree, then right subtree). -/
def treePreorder {α : Type*} : BinaryTree α → List α
  | .nil => []
  | .node key left right => key :: (treePreorder left ++ treePreorder right)

@[simp]
theorem treePreorder_nil {α : Type*} : treePreorder (.nil : BinaryTree α) = [] := rfl

@[simp]
theorem treePreorder_node {α : Type*} (key : α) (left right : BinaryTree α) :
    treePreorder (.node key left right) = key :: (treePreorder left ++ treePreorder right) := rfl

/-- `treePreorder` is a permutation of `BST.inorder`. -/
theorem treePreorder_perm_inorder {α : Type*} (t : BinaryTree α) :
    (treePreorder t).Perm (BST.inorder t) := by
  induction t with
  | nil => simp
  | node key left right ihL ihR =>
    simp only [treePreorder, BST.inorder]
    have h1 : (key :: (treePreorder left ++ treePreorder right)).Perm
        (key :: (BST.inorder left ++ BST.inorder right)) :=
      List.Perm.cons key (ihL.append ihR)
    exact h1.trans List.perm_middle.symm

theorem mem_treePreorder_iff {α : Type*} {x : α} {t : BinaryTree α} :
    x ∈ treePreorder t ↔ x ∈ BST.inorder t :=
  (treePreorder_perm_inorder t).mem_iff

@[simp]
theorem length_treePreorder {α : Type*} (t : BinaryTree α) :
    (treePreorder t).length = t.numNodes := by
  rw [(treePreorder_perm_inorder t).length_eq, BST.length_inorder]

/-- If `xs` and `ys` both avoid `231` and every element of `xs` is strictly less than every
element of `ys`, then `xs ++ ys` avoids `231`. -/
theorem avoids231_append {α : Type*} [LinearOrder α] {xs ys : List α}
    (hxs : Avoids231 xs) (hys : Avoids231 ys)
    (hsplit : ∀ x ∈ xs, ∀ y ∈ ys, x < y) :
    Avoids231 (xs ++ ys) := by
  intro i j k hi hj hk hij hjk ⟨hki, hij_val⟩
  rw [List.length_append] at hi hj hk
  by_cases hi_xs : i < xs.length
  · have hxi : (xs ++ ys)[i] = xs[i]'hi_xs := List.getElem_append_left hi_xs
    have hxi_mem : xs[i]'hi_xs ∈ xs := List.getElem_mem hi_xs
    by_cases hk_xs : k < xs.length
    · have hj_xs : j < xs.length := lt_trans hjk hk_xs
      have hxj : (xs ++ ys)[j] = xs[j]'hj_xs := List.getElem_append_left hj_xs
      have hxk : (xs ++ ys)[k] = xs[k]'hk_xs := List.getElem_append_left hk_xs
      rw [hxi, hxj] at hij_val
      rw [hxi, hxk] at hki
      exact hxs hi_xs hj_xs hk_xs hij hjk ⟨hki, hij_val⟩
    · have hk_ge : xs.length ≤ k := le_of_not_gt hk_xs
      have hk_ys : k - xs.length < ys.length := by omega
      have hxk : (xs ++ ys)[k] = ys[k - xs.length]'hk_ys := List.getElem_append_right hk_ge
      have hxk_mem : ys[k - xs.length]'hk_ys ∈ ys := List.getElem_mem hk_ys
      have hlt : xs[i]'hi_xs < ys[k - xs.length]'hk_ys := hsplit _ hxi_mem _ hxk_mem
      rw [hxi, hxk] at hki
      exact lt_asymm hlt hki
  · have hi_ge : xs.length ≤ i := le_of_not_gt hi_xs
    have hj_ge : xs.length ≤ j := le_trans hi_ge (le_of_lt hij)
    have hk_ge : xs.length ≤ k := le_trans hj_ge (le_of_lt hjk)
    have hi_ys : i - xs.length < ys.length := by omega
    have hj_ys : j - xs.length < ys.length := by omega
    have hk_ys : k - xs.length < ys.length := by omega
    have hxi : (xs ++ ys)[i] = ys[i - xs.length]'hi_ys := List.getElem_append_right hi_ge
    have hxj : (xs ++ ys)[j] = ys[j - xs.length]'hj_ys := List.getElem_append_right hj_ge
    have hxk : (xs ++ ys)[k] = ys[k - xs.length]'hk_ys := List.getElem_append_right hk_ge
    rw [hxi, hxj] at hij_val
    rw [hxi, hxk] at hki
    exact hys hi_ys hj_ys hk_ys (by omega) (by omega) ⟨hki, hij_val⟩

/-- If `xs` avoids `231` and every element of `xs` after the first element `> r` is also `> r`,
then `r :: xs` avoids `231`. -/
theorem avoids231_cons {α : Type*} [LinearOrder α] {r : α} {xs : List α}
    (hxs : Avoids231 xs)
    (hpart : ∀ j k (hj : j < xs.length) (hk : k < xs.length),
      j < k → r < xs[j]'hj → r < xs[k]'hk) :
    Avoids231 (r :: xs) := by
  intro i j k hi hj hk hij hjk ⟨hki, hij_val⟩
  simp only [List.length_cons] at hi hj hk
  rcases i with _ | i'
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hj' : j' < xs.length := by omega
    have hk' : k' < xs.length := by omega
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hij_val hki
    have hr_lt_k : r < xs[k']'hk' := hpart j' k' hj' hk' (by omega) hij_val
    exact lt_asymm hr_lt_k hki
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [List.getElem_cons_succ] at hij_val hki
    exact hxs (by omega) (by omega) (by omega) (by omega) (by omega) ⟨hki, hij_val⟩

/-- Preorder traversal of any BST avoids `231`. -/
theorem avoids231_treePreorder_of_isBST {α : Type*} [LinearOrder α] {t : BinaryTree α}
    (hbst : BST.IsBST t) : Avoids231 (treePreorder t) := by
  induction t with
  | nil =>
    intro i _ _ hi
    simp at hi
  | node root left right ihL ihR =>
    rw [treePreorder_node]
    have hleft_lt : ∀ x ∈ treePreorder left, x < root := by
      intro x hx
      exact hbst.lt_root_of_mem_left (mem_treePreorder_iff.mp hx)
    have hright_gt : ∀ y ∈ treePreorder right, root < y := by
      intro y hy
      exact hbst.root_lt_of_mem_right (mem_treePreorder_iff.mp hy)
    have happ : Avoids231 (treePreorder left ++ treePreorder right) := by
      refine avoids231_append (ihL hbst.left) (ihR hbst.right) ?_
      intro x hx y hy
      exact lt_trans (hleft_lt x hx) (hright_gt y hy)
    refine avoids231_cons happ ?_
    intro j k hj hk hjk hr_lt_j
    rw [List.length_append] at hj hk
    by_cases hj_left : j < (treePreorder left).length
    · rw [List.getElem_append_left hj_left] at hr_lt_j
      have hlt_root := hleft_lt _ (List.getElem_mem hj_left)
      exact False.elim (lt_asymm hr_lt_j hlt_root)
    · have hj_ge : (treePreorder left).length ≤ j := le_of_not_gt hj_left
      have hk_ge : (treePreorder left).length ≤ k := le_trans hj_ge (le_of_lt hjk)
      have hk_right : k - (treePreorder left).length < (treePreorder right).length := by omega
      rw [List.getElem_append_right hk_ge]
      exact hright_gt _ (List.getElem_mem hk_right)

/-- For any certified BST `T : BST.BSTree n`, its preorder traversal `treePreorder T.tree`
is a strict permutation of `Fin n` and avoids `231`. -/
theorem bstree_preorder_isStrictPermutation_and_avoids231 {n : ℕ} (T : BST.BSTree n) :
    IsStrictPermutation (treePreorder T.tree) ∧ Avoids231 (treePreorder T.tree) := by
  have hperm : (treePreorder T.tree).Perm (BST.inorder T.tree) :=
    treePreorder_perm_inorder T.tree
  have hnodup : (treePreorder T.tree).Nodup := hperm.nodup_iff.mpr T.inorder_nodup
  have hlen : (treePreorder T.tree).length = n := by
    rw [length_treePreorder, T.numNodes_eq]
  exact ⟨⟨hnodup, hlen⟩, avoids231_treePreorder_of_isBST T.isBST⟩

end DynamicallySuboptimal.Snapshot
