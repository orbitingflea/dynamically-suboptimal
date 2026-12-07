import DynamicallySuboptimal.BST.Preorder
import DynamicallySuboptimal.PatternAvoidance.PermutationPattern

/-! Preorder requests in the sequence and grid conventions used by the cost theorems. -/

namespace DynamicallySuboptimal.Traversal

open Snapshot DynamicallySuboptimal.Geometry

/-- Every vertex has at most one nonempty child. -/
def IsPath {α : Type*} : BinaryTree α → Prop
  | .nil => True
  | .node _ l r => (l = .nil ∨ r = .nil) ∧ IsPath l ∧ IsPath r

def pattern231 : Equiv.Perm (Fin 3) :=
  (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2)

theorem avoidsPermutation231_of_avoids231 {n : ℕ} {xs : List (Fin n)} (h : Avoids231 xs) :
    AvoidsPermutation pattern231 (initialGrid xs) := by
  rintro ⟨rows, cols, hr, hc, hm⟩
  have each (a : Fin 3) : ∃ i : Fin xs.length,
      rows a = ((i.val + 1 : ℕ) : ℤ) ∧ cols (pattern231 a) = xs.get i := by
    obtain ⟨i, hi, eq⟩ := mem_initialGrid_iff.mp (hm a)
    exact ⟨⟨i, hi⟩, congrArg Prod.snd eq, congrArg Prod.fst eq⟩
  choose t ht hcol using each
  have htime : StrictMono t := by
    intro a b hab
    have lt := hr hab
    rw [ht, ht] at lt
    change (t a).val < (t b).val
    omega
  have comparable (a b : Fin 3) (hab : pattern231 a < pattern231 b) :
      xs.get (t a) < xs.get (t b) := by
    simpa only [← hcol] using hc hab
  exact h (t 0).isLt (t 1).isLt (t 2).isLt (htime (by decide)) (htime (by decide))
    ⟨comparable 2 0 (by decide), comparable 0 1 (by decide)⟩

theorem preorder_strictPermutation {n : ℕ} (U : BST.BSTree n) :
    IsStrictPermutation (treePreorder U.tree) :=
  (bstree_preorder_isStrictPermutation_and_avoids231 U).1

theorem preorder_avoidsPermutation231 {n : ℕ} (U : BST.BSTree n) :
    AvoidsPermutation pattern231 (initialGrid (treePreorder U.tree)) :=
  avoidsPermutation231_of_avoids231 (bstree_preorder_isStrictPermutation_and_avoids231 U).2

end DynamicallySuboptimal.Traversal
