import Mathlib.Data.List.Sort
import Mathlib.Data.Tree.Basic

namespace DynamicallySuboptimal.BST

/-! # Finite binary-search trees

This file supplies the small, executable tree kernel used by the geometric
development. The representation keeps the underlying Mathlib `BinaryTree`, and
the certificate on `BSTree n` states that its inorder traversal is the strictly
increasing enumeration of `Fin n`.
-/

universe u

variable {α : Type u}

/-- Inorder traversal of a binary tree. -/
def inorder : BinaryTree α → List α
  | .nil => []
  | .node key left right => inorder left ++ key :: inorder right

@[simp]
theorem inorder_nil : inorder (.nil : BinaryTree α) = [] := rfl

@[simp]
theorem inorder_node (key : α) (left right : BinaryTree α) :
    inorder (.node key left right) = inorder left ++ key :: inorder right := rfl

/-- Inorder traversal contains exactly one list element per tree node. -/
@[simp]
theorem length_inorder (tree : BinaryTree α) :
    (inorder tree).length = tree.numNodes := by
  induction tree with
  | nil => rfl
  | node key left right ihLeft ihRight =>
      simp only [inorder, List.length_append, List.length_cons, ihLeft, ihRight]
      change left.numNodes + (right.numNodes + 1) = left.numNodes + right.numNodes + 1
      omega

/-- Structural membership, expressed through the inorder traversal. -/
def Mem (key : α) (tree : BinaryTree α) : Prop := key ∈ inorder tree

instance : Membership α (BinaryTree α) := ⟨fun tree key => Mem key tree⟩

@[simp]
theorem not_mem_nil (key : α) : key ∉ (.nil : BinaryTree α) := by
  change key ∉ inorder (.nil : BinaryTree α)
  simp

@[simp]
theorem mem_node_iff {key root : α} {left right : BinaryTree α} :
    key ∈ (BinaryTree.node root left right) ↔
      key ∈ left ∨ key = root ∨ key ∈ right := by
  change key ∈ inorder left ++ root :: inorder right ↔
    key ∈ inorder left ∨ key = root ∨ key ∈ inorder right
  simp

/-- The inorder characterization of the strict binary-search-tree invariant. -/
def IsBST [LT α] (tree : BinaryTree α) : Prop :=
  (inorder tree).Pairwise (· < ·)

namespace IsBST

variable [LinearOrder α]

theorem left {key : α} {left right : BinaryTree α}
    (h : IsBST (.node key left right)) : IsBST left := by
  exact (List.pairwise_append.mp h).1

theorem right {key : α} {left right : BinaryTree α}
    (h : IsBST (.node key left right)) : IsBST right := by
  exact (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).2

theorem lt_root_of_mem_left {key x : α} {left right : BinaryTree α}
    (h : IsBST (.node key left right)) (hx : x ∈ left) : x < key := by
  exact (List.pairwise_append.mp h).2.2 x hx key (by simp)

theorem root_lt_of_mem_right {key x : α} {left right : BinaryTree α}
    (h : IsBST (.node key left right)) (hx : x ∈ right) : key < x := by
  exact (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 x hx

end IsBST

/-- Root-to-key search using the BST ordering.  Failure is explicit so the
same operation remains meaningful on incomplete or malformed raw trees. -/
def searchPath? [LinearOrder α] : BinaryTree α → α → Option (List α)
  | .nil, _ => none
  | .node root left right, key =>
      if key < root then
        (searchPath? left key).map (root :: ·)
      else if root < key then
        (searchPath? right key).map (root :: ·)
      else
        some [root]

/-- The searched path, with `[]` representing a failed search. -/
def searchPath [LinearOrder α] (tree : BinaryTree α) (key : α) : List α :=
  (searchPath? tree key).getD []

@[simp]
theorem searchPath?_nil [LinearOrder α] (key : α) :
    searchPath? (.nil : BinaryTree α) key = none := rfl

private theorem mem_node_iff_of_lt {root key : α} {left right : BinaryTree α}
    [LinearOrder α] (hbst : IsBST (BinaryTree.node root left right))
    (hlt : key < root) :
    key ∈ (BinaryTree.node root left right) ↔ key ∈ left := by
  constructor
  · intro hmem
    rcases mem_node_iff.mp hmem with hleft | hroot | hright
    · exact hleft
    · exact False.elim (ne_of_lt hlt hroot)
    · exact False.elim
        (asymm hlt (hbst.root_lt_of_mem_right hright))
  · exact fun hleft => mem_node_iff.mpr (Or.inl hleft)

private theorem mem_node_iff_of_gt {root key : α} {left right : BinaryTree α}
    [LinearOrder α] (hbst : IsBST (BinaryTree.node root left right))
    (hgt : root < key) :
    key ∈ (BinaryTree.node root left right) ↔ key ∈ right := by
  constructor
  · intro hmem
    rcases mem_node_iff.mp hmem with hleft | hroot | hright
    · exact False.elim
        (asymm (hbst.lt_root_of_mem_left hleft) hgt)
    · exact False.elim (ne_of_gt hgt hroot)
    · exact hright
  · exact fun hright => mem_node_iff.mpr (Or.inr (Or.inr hright))

/-- Ordered search succeeds exactly for structural members of a BST. -/
theorem searchPath?_isSome_iff_mem [LinearOrder α] {tree : BinaryTree α}
    (hbst : IsBST tree) (key : α) :
    (searchPath? tree key).isSome = true ↔ key ∈ tree := by
  induction tree with
  | nil => simp [searchPath?]
  | node root left right ihLeft ihRight =>
      by_cases hlt : key < root
      · simp only [searchPath?, ite_eq_left hlt, Option.isSome_map]
        rw [ihLeft hbst.left, mem_node_iff_of_lt hbst hlt]
      · by_cases hgt : root < key
        · simp only [searchPath?, ite_eq_right hlt, ite_eq_left hgt, Option.isSome_map]
          rw [ihRight hbst.right, mem_node_iff_of_gt hbst hgt]
        · have hEq : key = root := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          subst key
          simp [searchPath?]

/-- A finite BST containing every key `Fin n`, certified by its inorder list. -/
structure BSTree (n : ℕ) where
  tree : BinaryTree (Fin n)
  inorder_eq_finRange : inorder tree = List.finRange n

namespace BSTree

variable {n : ℕ}

@[ext]
theorem ext {first second : BSTree n} (h : first.tree = second.tree) :
    first = second := by
  cases first
  cases second
  simp_all

instance : Coe (BSTree n) (BinaryTree (Fin n)) := ⟨BSTree.tree⟩

/-- The certified tree is a strict BST. -/
theorem isBST (tree : BSTree n) : IsBST tree.tree := by
  rw [IsBST, tree.inorder_eq_finRange]
  exact (List.sortedLT_finRange n).pairwise

/-- The tree contains exactly `n` nodes. -/
@[simp]
theorem numNodes_eq (tree : BSTree n) : tree.tree.numNodes = n := by
  rw [← length_inorder, tree.inorder_eq_finRange, List.length_finRange]

/-- Every key in `Fin n` occurs in the certified tree. -/
theorem mem (tree : BSTree n) (key : Fin n) : key ∈ tree.tree := by
  change key ∈ inorder tree.tree
  rw [tree.inorder_eq_finRange]
  exact List.mem_finRange key

/-- No key occurs twice in the certified tree. -/
theorem inorder_nodup (tree : BSTree n) : (inorder tree.tree).Nodup := by
  rw [tree.inorder_eq_finRange]
  exact (List.sortedLT_finRange n).nodup

/-- The root-to-key path.  The certificate proves that the fallback branch is
unreachable, while retaining a directly executable definition. -/
def searchPath (tree : BSTree n) (key : Fin n) : List (Fin n) :=
  BST.searchPath tree.tree key

theorem exists_searchPath?_eq_some (tree : BSTree n) (key : Fin n) :
    ∃ path, searchPath? tree.tree key = some path := by
  exact Option.isSome_iff_exists.mp
    ((searchPath?_isSome_iff_mem tree.isBST key).2 (tree.mem key))

/-- Ordered search on a certified tree returns its public total path. -/
@[simp]
theorem searchPath?_eq_some_searchPath (tree : BSTree n) (key : Fin n) :
    searchPath? tree.tree key = some (tree.searchPath key) := by
  obtain ⟨path, hpath⟩ := tree.exists_searchPath?_eq_some key
  simp [BSTree.searchPath, BST.searchPath, hpath]

/-- Zero-based depth of a key in a certified tree. -/
def depth (tree : BSTree n) (key : Fin n) : ℕ :=
  (tree.searchPath key).length - 1

end BSTree

end DynamicallySuboptimal.BST
