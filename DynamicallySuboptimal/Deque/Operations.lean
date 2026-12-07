import DynamicallySuboptimal.Deque.LifetimeBasic
import DynamicallySuboptimal.BST.InitialTree
import Mathlib.Data.Finset.Sort

/-!
# Physical Deque Update Primitives

Keyed deque operations and embedded initial-tree histories used by the
geometric Greedy deque theorem.
-/

namespace DynamicallySuboptimal.Deque.Operations

open BST

/-- One operation together with the actual key being inserted or removed. -/
abbrev KeyedOp (n : ℕ) := Op × Fin n

/-- Embed the standard common-floor history of an arbitrary prescribed tree
in the ordered subset of physical keys that are initially present. -/
noncomputable def treeHistory {n : ℕ} (s : Finset (Fin n)) (T : BSTree s.card) : History n :=
  T.initialStack.image fun p => (s.orderEmbOfFin rfl p.1, p.2)

theorem treeHistory_nonpositive {n : ℕ} (s : Finset (Fin n)) (T : BSTree s.card) :
    ∀ p ∈ treeHistory s T, p.2 ≤ 0 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  exact T.initialStack_row_nonpositive hq

end DynamicallySuboptimal.Deque.Operations
