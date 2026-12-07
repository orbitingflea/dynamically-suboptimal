import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Data.Tree.Basic
import Mathlib.Order.Lattice.Nat
import DynamicallySuboptimal.AbstractBridge

set_option autoImplicit false

/-!
# Dynamically suboptimal: formal abstract

This file states the definitions and main theorems of `DynamicallySuboptimal`
using Lean core and Mathlib. Lean verifies every proof through
`DynamicallySuboptimal.AbstractBridge`, and `DynamicallySuboptimalTests.AxiomAudit`
checks that all 14 theorems depend only on `propext`, `Classical.choice`, and
`Quot.sound`.
-/

namespace DynamicallySuboptimal.Abstract

/-! ## Binary trees and binary search trees -/

/-
`IsBST t` requires a strictly increasing inorder traversal; each theorem states
full key coverage (`∀ key, key ∈ inorder T`) as a separate hypothesis.
`depth` assigns depth `0` to the root.
-/

def inorder {α : Type*} : BinaryTree α → List α
  | .nil => []
  | .node key left right => inorder left ++ key :: inorder right

def preorder {α : Type*} : BinaryTree α → List α
  | .nil => []
  | .node key left right => key :: (preorder left ++ preorder right)

def IsBST {α : Type*} [LT α] (t : BinaryTree α) : Prop :=
  (inorder t).Pairwise (· < ·)

def IsPath {α : Type*} : BinaryTree α → Prop
  | .nil => True
  | .node _ left right => (left = .nil ∨ right = .nil) ∧ IsPath left ∧ IsPath right

def searchPath {α : Type*} [LinearOrder α] (x : α) : BinaryTree α → List α
  | .nil => []
  | .node key left right =>
      key ::
        (if x < key then searchPath x left
         else if key < x then searchPath x right
         else [])

def depth {α : Type*} [LinearOrder α] (t : BinaryTree α) (x : α) : ℕ :=
  (searchPath x t).length - 1

/-! ## Request sequences -/

def IsPermutation {n : ℕ} (X : List (Fin n)) : Prop :=
  X.Nodup ∧ X.length = n

def ContainsPattern {s n : ℕ} (π : Equiv.Perm (Fin s)) (X : List (Fin n)) : Prop :=
  ∃ (time : Fin s → ℕ) (key : Fin s → Fin n),
    StrictMono time ∧ StrictMono key ∧ ∀ i, X[time i]? = some (key (π i))

def AvoidsPattern {s n : ℕ} (π : Equiv.Perm (Fin s)) (X : List (Fin n)) : Prop :=
  ¬ ContainsPattern π X

/-! ## Bottom-up splay trees -/

/-
`descend` records ancestor frames `(wentLeft, ancestorKey, siblingSubtree)`,
nearest ancestor first. `rotateUp` performs bottom-up zig-zig and zig-zag
double rotations plus at most one final zig, returning `(rotations, tree)`.
-/

def rotateRight {α : Type*} : BinaryTree α → BinaryTree α
  | .node g (.node p a b) c => .node p a (.node g b c)
  | t => t

def rotateLeft {α : Type*} : BinaryTree α → BinaryTree α
  | .node g a (.node p b c) => .node p (.node g a b) c
  | t => t

def attach {α : Type*} : Bool × α × BinaryTree α → BinaryTree α → BinaryTree α
  | (true, p, other), t => .node p t other
  | (false, p, other), t => .node p other t

def descend {α : Type*} [LinearOrder α] (x : α) :
    List (Bool × α × BinaryTree α) → BinaryTree α →
      Option (BinaryTree α × List (Bool × α × BinaryTree α))
  | _, .nil => none
  | frames, .node key left right =>
      if x < key then descend x ((true, key, right) :: frames) left
      else if key < x then descend x ((false, key, left) :: frames) right
      else some (.node key left right, frames)

def rotateUp {α : Type*} :
    BinaryTree α → List (Bool × α × BinaryTree α) → ℕ × BinaryTree α
  | t, [] => (0, t)
  | t, [(true, p, other)] => (1, rotateRight (.node p t other))
  | t, [(false, p, other)] => (1, rotateLeft (.node p other t))
  | t, p :: g :: frames =>
      let rotated :=
        match p.1, g.1 with
        | true, true => rotateRight (rotateRight (attach g (attach p t)))
        | false, false => rotateLeft (rotateLeft (attach g (attach p t)))
        | true, false => rotateLeft (attach g (rotateRight (attach p t)))
        | false, true => rotateRight (attach g (rotateLeft (attach p t)))
      let result := rotateUp rotated frames
      (2 + result.1, result.2)

def splay {α : Type*} [LinearOrder α] (x : α) (t : BinaryTree α) : ℕ × BinaryTree α :=
  match descend x [] t with
  | none => (0, t)
  | some (subtree, frames) => rotateUp subtree frames

def splayCost {α : Type*} [LinearOrder α] : BinaryTree α → List α → ℕ
  | _, [] => 0
  | t, x :: xs => (searchPath x t).length + splayCost (splay x t).2 xs

def splayRotations {α : Type*} [LinearOrder α] : BinaryTree α → List α → ℕ
  | _, [] => 0
  | t, x :: xs => (splay x t).1 + splayRotations (splay x t).2 xs

/-! ## Bottom-up splay splits -/

/-
`splitAt` splays `x` to the root and deletes it, returning
`(left, right, visits, rotations)`.
-/

def splitAt {α : Type*} [LinearOrder α] (x : α) (t : BinaryTree α) :
    BinaryTree α × BinaryTree α × ℕ × ℕ :=
  match descend x [] t with
  | none => (.nil, .nil, 0, 0)
  | some (subtree, frames) =>
      match rotateUp subtree frames with
      | (rotations, .node _ left right) => (left, right, (searchPath x t).length, rotations)
      | (_, .nil) => (.nil, .nil, 0, 0)

set_option wf.preprocess false in
def splitCost {α : Type*} [LinearOrder α] : BinaryTree α → List α → ℕ
  | _, [] => 0
  | t, x :: xs =>
      let (left, right, visits, _) := splitAt x t
      visits + splitCost left (xs.filter (· < x)) + splitCost right (xs.filter (x < ·))
termination_by _ xs => xs.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

set_option wf.preprocess false in
def splitRotations {α : Type*} [LinearOrder α] : BinaryTree α → List α → ℕ
  | _, [] => 0
  | t, x :: xs =>
      let (left, right, _, rotations) := splitAt x t
      rotations + splitRotations left (xs.filter (· < x)) +
        splitRotations right (xs.filter (x < ·))
termination_by _ xs => xs.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-! ## Geometric Greedy -/

/-
`treePoints t` encodes an initial BST in nonpositive rows, filling column `key`
from `-maxDepth` up to `-depth t key`.
-/

def RectangleEmpty {n : ℕ} (G : Finset (Fin n × ℤ)) (t : ℕ)
    (a x : Fin n) (bottom : ℤ) : Prop :=
  (x, bottom) ∈ G ∧ bottom < (t : ℤ) ∧
    ∀ p ∈ G, ((min a x ≤ p.1 ∧ p.1 ≤ max a x) ∧ bottom ≤ p.2 ∧ p.2 ≤ (t : ℤ)) →
      p = (x, bottom)

noncomputable def greedyRow {n : ℕ} (G : Finset (Fin n × ℤ)) (t : ℕ) (a : Fin n) :
    Finset (Fin n) := by
  classical
  exact insert a (Finset.univ.filter fun x => ∃ bottom : ℤ, RectangleEmpty G t a x bottom)

noncomputable def greedyCostFrom {n : ℕ} : Finset (Fin n × ℤ) → ℕ → List (Fin n) → ℕ
  | _, _, [] => 0
  | G, t, a :: rest =>
      (greedyRow G t a).card +
        greedyCostFrom (G ∪ (greedyRow G t a).image fun x => (x, (t : ℤ))) (t + 1) rest

noncomputable def greedyCost {n : ℕ} (X : List (Fin n)) : ℕ :=
  greedyCostFrom ∅ 1 X

def treePoints {n : ℕ} (t : BinaryTree (Fin n)) : Finset (Fin n × ℤ) :=
  Finset.univ.biUnion fun key =>
    (Finset.Icc (-((Finset.univ.sup (depth t) : ℕ) : ℤ)) (-((depth t key : ℕ) : ℤ))).image
      fun row => (key, row)

def splitComponent {n : ℕ} (cut : Finset (Fin n)) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y => ∀ p ∈ cut, ¬ (min a y ≤ p ∧ p ≤ max a y)

noncomputable def greedySplitCostFrom {n : ℕ} :
    Finset (Fin n × ℤ) → Finset (Fin n) → ℕ → List (Fin n) → ℕ
  | _, _, _, [] => 0
  | G, cut, t, a :: rest =>
      let touched := greedyRow G t a ∩ splitComponent cut a
      touched.card +
        greedySplitCostFrom (G ∪ touched.image fun x => (x, (t : ℤ)))
          (insert a cut) (t + 1) rest

/-! ## Weakly visible grids and strictly visible points -/

/-
`colHeightBelow G u t` returns the largest occupied row below `t` in column `u`,
or `0` when no positive row below `t` is occupied.
-/

def colHeightBelow {n : ℕ} (G : Finset (Fin n × ℤ)) (u : Fin n) (t : ℤ) : ℤ :=
  ((G.filter fun p => p.1 = u ∧ p.2 < t).image Prod.snd).fold max 0 id

def WeaklyVisible {n : ℕ} (X : List (Fin n)) (G : Finset (Fin n × ℤ)) : Prop :=
  ∀ p ∈ G, ∃ (i : ℕ) (hi : i < X.length), p.2 = ((i + 1 : ℕ) : ℤ) ∧
    (p.1 ≠ X[i] → ∀ y : Fin n, min X[i] p.1 ≤ y ∧ y ≤ max X[i] p.1 →
      colHeightBelow G y p.2 ≤ colHeightBelow G p.1 p.2)

def IsStrictlyVisible {n : ℕ} (X : List (Fin n)) (G : Finset (Fin n × ℤ))
    (p : Fin n × ℤ) : Prop :=
  (∀ (i : ℕ) (hi : i < X.length), p ≠ (X[i], ((i + 1 : ℕ) : ℤ))) ∧
    ∃ (i : ℕ) (hi : i < X.length), p.2 = ((i + 1 : ℕ) : ℤ) ∧ p.1 ≠ X[i] ∧
      0 < colHeightBelow G p.1 p.2 ∧
      ∀ y : Fin n, min X[i] p.1 ≤ y ∧ y ≤ max X[i] p.1 → y ≠ p.1 →
        colHeightBelow G y p.2 < colHeightBelow G p.1 p.2

noncomputable def strictlyVisible {n : ℕ} (X : List (Fin n)) (G : Finset (Fin n × ℤ)) :
    Finset (Fin n × ℤ) := by
  classical
  exact G.filter (IsStrictlyVisible X G)

/-! ## Full deques -/

/-
Splay deque execution depends only on tree shape (`BinaryTree Unit`).
`dequeStep` returns `(visits, rotations, nextShape)`.
-/

def mirror {α : Type*} : BinaryTree α → BinaryTree α
  | .nil => .nil
  | .node key left right => .node key (mirror right) (mirror left)

def orient {α : Type*} (atMin : Bool) (t : BinaryTree α) : BinaryTree α :=
  if atMin then t else mirror t

def descendMin {α : Type*} :
    List (α × BinaryTree α) → BinaryTree α →
      Option (α × BinaryTree α × List (α × BinaryTree α))
  | _, .nil => none
  | frames, .node key .nil right => some (key, right, frames)
  | frames, .node key (.node child l m) right =>
      descendMin ((key, right) :: frames) (.node child l m)

def rotateMinUp {α : Type*} : BinaryTree α → List (α × BinaryTree α) → ℕ × BinaryTree α
  | t, [] => (0, t)
  | t, [(p, b)] => (1, rotateRight (.node p t b))
  | t, (p, b) :: (g, c) :: frames =>
      let result := rotateMinUp (rotateRight (rotateRight (.node g (.node p t b) c))) frames
      (2 + result.1, result.2)

def dequeTreePoints {n : ℕ} (s : Finset (Fin n)) (t : BinaryTree (Fin s.card)) :
    Finset (Fin n × ℤ) :=
  (treePoints t).image fun p => (s.orderEmbOfFin rfl p.1, p.2)

inductive DequeOp
  | pushMin
  | pushMax
  | popMin
  | popMax

def DequeOp.isPush : DequeOp → Bool
  | .pushMin => true
  | .pushMax => true
  | .popMin => false
  | .popMax => false

def DequeOp.isMin : DequeOp → Bool
  | .pushMin => true
  | .pushMax => false
  | .popMin => true
  | .popMax => false

def dequeStep (op : DequeOp) (t : BinaryTree Unit) : ℕ × ℕ × BinaryTree Unit :=
  if op.isPush then (1, 0, orient op.isMin (.node () .nil (orient op.isMin t)))
  else
    match descendMin [] (orient op.isMin t) with
    | none => (0, 0, t)
    | some (endpoint, right, frames) =>
        let (rotations, splayed) := rotateMinUp (.node endpoint .nil right) frames
        (frames.length + 1, rotations, orient op.isMin splayed.right)

def dequeCost : BinaryTree Unit → List DequeOp → ℕ
  | _, [] => 0
  | t, op :: ops => (dequeStep op t).1 + dequeCost (dequeStep op t).2.2 ops

def dequeRotations : BinaryTree Unit → List DequeOp → ℕ
  | _, [] => 0
  | t, op :: ops => (dequeStep op t).2.1 + dequeRotations (dequeStep op t).2.2 ops

def DequeLegal : ℕ → List DequeOp → Prop
  | _, [] => True
  | size, op :: ops =>
      (op.isPush = true ∨ 0 < size) ∧
        DequeLegal (if op.isPush then size + 1 else size - 1) ops

/-
For keyed Greedy deques, `dequeTreePoints s t` embeds an initial BST onto
`s ⊆ Fin n` in order, and `RemainsPresent` requires continuous presence from
row `lo` through step `j`.
-/

def dequeNext {n : ℕ} (present : Finset (Fin n)) (o : DequeOp × Fin n) : Finset (Fin n) :=
  if o.1.isPush then insert o.2 present else present.erase o.2

def dequePresentBefore {n : ℕ} (s : Finset (Fin n))
    (ops : List (DequeOp × Fin n)) (i : ℕ) : Finset (Fin n) :=
  (ops.take i).foldl dequeNext s

def DequeAllowed {n : ℕ} (present : Finset (Fin n)) (o : DequeOp × Fin n) : Prop :=
  (o.2 ∈ present ↔ o.1.isPush = false) ∧
    (o.1.isMin = true → ∀ z ∈ insert o.2 present, o.2 ≤ z) ∧
    (o.1.isMin = false → ∀ z ∈ insert o.2 present, z ≤ o.2)

def DequeKeyedLegal {n : ℕ} : Finset (Fin n) → List (DequeOp × Fin n) → Prop
  | _, [] => True
  | present, o :: ops => DequeAllowed present o ∧ DequeKeyedLegal (dequeNext present o) ops

def RemainsPresent {n : ℕ} (s : Finset (Fin n)) (ops : List (DequeOp × Fin n)) (x : Fin n)
    (lo : ℤ) (j : ℕ) : Prop :=
  lo < (j : ℤ) + 1 ∧ ∀ k ≤ j, lo < (k : ℤ) + 1 → x ∈ dequePresentBefore s ops k

noncomputable def dequeGreedyRow {n : ℕ} (s : Finset (Fin n)) (ops : List (DequeOp × Fin n))
    (i : ℕ) (G : Finset (Fin n × ℤ)) (a : Fin n) : Finset (Fin n) := by
  classical
  exact insert a (Finset.univ.filter fun x => ∃ d : ℤ,
    RemainsPresent s ops a d i ∧ RemainsPresent s ops x d i ∧
      RectangleEmpty G (i + 1) a x d)

noncomputable def dequeGreedyHistory {n : ℕ} (s : Finset (Fin n)) (H : Finset (Fin n × ℤ))
    (ops : List (DequeOp × Fin n)) : ℕ → Finset (Fin n × ℤ)
  | 0 => H
  | i + 1 =>
      let G := dequeGreedyHistory s H ops i
      if hi : i < ops.length then
        G ∪ (dequeGreedyRow s ops i G ops[i].2).image fun x => (x, ((i + 1 : ℕ) : ℤ))
      else G

noncomputable def dequeGreedyCost {n : ℕ} (s : Finset (Fin n)) (H : Finset (Fin n × ℤ))
    (ops : List (DequeOp × Fin n)) : ℕ :=
  ∑ i : Fin ops.length,
    (dequeGreedyRow s ops i (dequeGreedyHistory s H ops i) ops[i].2).card

/-! ## Main theorems -/

set_option smartUnfolding false

/-! ### 1. Linear bound for pattern-avoiding weakly visible grids -/

theorem weaklyVisible_linear (s b : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ)
      (X : List (Fin n)) (G : Finset (Fin n × ℤ)),
      X.length = n → AvoidsPattern π X → WeaklyVisible X G →
      G.card ≤ b * (strictlyVisible X G).card → G.card ≤ C * n :=
  AbstractBridge.weaklyVisible_linear s b

/-! ### 2. Fixed-pattern-avoiding permutations -/

theorem splay_patternAvoiding_linear (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ)
      (T : BinaryTree (Fin n)) (X : List (Fin n)),
      IsBST T → (∀ key : Fin n, key ∈ inorder T) →
      IsPermutation X → AvoidsPattern π X → splayCost T X ≤ C * X.length :=
  AbstractBridge.splay_patternAvoiding_linear s

theorem greedy_patternAvoiding_linear (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)),
      (∀ (n : ℕ) (X : List (Fin n)),
        IsPermutation X → AvoidsPattern π X → greedyCost X ≤ C * X.length) ∧
      (∀ (n : ℕ) (T : BinaryTree (Fin n)) (X : List (Fin n)),
        IsBST T → (∀ key : Fin n, key ∈ inorder T) →
        IsPermutation X → AvoidsPattern π X →
        greedyCostFrom (treePoints T) 1 X ≤ C * X.length) :=
  AbstractBridge.greedy_patternAvoiding_linear s

/-! ### 3. Traversals and paths -/

theorem splay_search_rotations {n : ℕ} (T : BinaryTree (Fin n)) (X : List (Fin n))
    (hT : IsBST T) (hkeys : ∀ key : Fin n, key ∈ inorder T) :
    splayCost T X = splayRotations T X + X.length :=
  AbstractBridge.splay_search_rotations T X hT hkeys

theorem splay_traversal_linear :
    ∃ C : ℕ, ∀ (n : ℕ) (T U : BinaryTree (Fin n)),
      IsBST T → (∀ key : Fin n, key ∈ inorder T) →
      IsBST U → (∀ key : Fin n, key ∈ inorder U) →
      splayCost T (preorder U) ≤ C * n :=
  AbstractBridge.splay_traversal_linear

theorem splay_path_linear :
    ∃ C : ℕ, ∀ (n : ℕ) (T U : BinaryTree (Fin n)),
      IsBST T → (∀ key : Fin n, key ∈ inorder T) →
      IsBST U → (∀ key : Fin n, key ∈ inorder U) → IsPath U →
      splayCost T (preorder U) ≤ C * n :=
  AbstractBridge.splay_path_linear

theorem greedy_traversal_linear :
    ∃ C : ℕ, ∀ (n : ℕ) (T U : BinaryTree (Fin n)),
      IsBST T → (∀ key : Fin n, key ∈ inorder T) →
      IsBST U → (∀ key : Fin n, key ∈ inorder U) →
      greedyCostFrom (treePoints T) 1 (preorder U) ≤ C * n :=
  AbstractBridge.greedy_traversal_linear

theorem greedy_path_linear :
    ∃ C : ℕ, ∀ (n : ℕ) (T U : BinaryTree (Fin n)),
      IsBST T → (∀ key : Fin n, key ∈ inorder T) →
      IsBST U → (∀ key : Fin n, key ∈ inorder U) → IsPath U →
      greedyCostFrom (treePoints T) 1 (preorder U) ≤ C * n :=
  AbstractBridge.greedy_path_linear

/-! ### 4. Splits -/

theorem splay_split_linear :
    ∃ C : ℕ, ∀ (n : ℕ) (T : BinaryTree (Fin n)) (xs : List (Fin n)),
      IsBST T → (∀ key : Fin n, key ∈ inorder T) → xs.Nodup →
      splitCost T xs ≤ C * n :=
  AbstractBridge.splay_split_linear (fun _ t xs => splitCost t xs)
    (fun _ _ => splitCost.eq_1 _) (fun _ _ _ _ => splitCost.eq_2 _ _ _)

theorem splay_split_rotations {n : ℕ} (T : BinaryTree (Fin n)) (xs : List (Fin n))
    (hT : IsBST T) (hkeys : ∀ key : Fin n, key ∈ inorder T) (hxs : xs.Nodup) :
    splitCost T xs = splitRotations T xs + xs.length :=
  AbstractBridge.splay_split_rotations splitCost (fun _ => splitCost.eq_1 _)
    (fun _ _ _ => splitCost.eq_2 _ _ _) splitRotations (fun _ => splitRotations.eq_1 _)
    (fun _ _ _ => splitRotations.eq_2 _ _ _) T xs hT hkeys hxs

theorem greedy_split_linear :
    ∃ C : ℕ, ∀ (n : ℕ) (T : BinaryTree (Fin n)) (xs : List (Fin n)),
      IsBST T → (∀ key : Fin n, key ∈ inorder T) → xs.Nodup →
      greedySplitCostFrom (treePoints T) ∅ 1 xs ≤ C * n :=
  AbstractBridge.greedy_split_linear

/-! ### 5. Full deques -/

theorem splay_deque_linear :
    ∃ C : ℕ, ∀ (t : BinaryTree Unit) (ops : List DequeOp), DequeLegal t.numNodes ops →
      dequeCost t ops ≤ C * (t.numNodes + ops.length) :=
  AbstractBridge.splay_deque_linear DequeOp.isPush DequeOp.isMin

theorem splay_deque_rotations_linear :
    ∃ C : ℕ, ∀ (t : BinaryTree Unit) (ops : List DequeOp), DequeLegal t.numNodes ops →
      dequeRotations t ops ≤ C * (t.numNodes + ops.length) :=
  AbstractBridge.splay_deque_rotations_linear DequeOp.isPush DequeOp.isMin

theorem greedy_deque_linear :
    ∃ C : ℕ, ∀ (n : ℕ) (s : Finset (Fin n)) (T : BinaryTree (Fin s.card))
      (ops : List (DequeOp × Fin n)),
      IsBST T → (∀ key : Fin s.card, key ∈ inorder T) → DequeKeyedLegal s ops →
      dequeGreedyCost s (dequeTreePoints s T) ops ≤ C * (s.card + ops.length) :=
  AbstractBridge.greedy_deque_linear DequeOp.isPush DequeOp.isMin

end DynamicallySuboptimal.Abstract
