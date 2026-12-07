import DynamicallySuboptimal.Traversal.OrdinaryGreedy
import DynamicallySuboptimal.Traversal.SplayTheorem
import DynamicallySuboptimal.Split.SplayRotations
import DynamicallySuboptimal.Split.GreedyTheorem
import DynamicallySuboptimal.Deque.SplayTheorem
import DynamicallySuboptimal.Deque.GreedyTheorem

/-!
# Bridge from `DynamicallySuboptimal.Abstract` to Internal Proofs

`Model` mirrors the definitions of `DynamicallySuboptimal.Abstract` needed by
the bridge proofs. The remainder of this module relates each `Model` definition
to its internal counterpart under the hypotheses used by the proofs and proves
the 14 bridge theorems consumed by `DynamicallySuboptimal.Abstract`.
-/

set_option autoImplicit false

namespace DynamicallySuboptimal.AbstractBridge

namespace Model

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
      key :: (if x < key then searchPath x left else if key < x then searchPath x right else [])

def depth {α : Type*} [LinearOrder α] (t : BinaryTree α) (x : α) : ℕ :=
  (searchPath x t).length - 1

def IsPermutation {n : ℕ} (X : List (Fin n)) : Prop :=
  X.Nodup ∧ X.length = n

def ContainsPattern {s n : ℕ} (π : Equiv.Perm (Fin s)) (X : List (Fin n)) : Prop :=
  ∃ (time : Fin s → ℕ) (key : Fin s → Fin n),
    StrictMono time ∧ StrictMono key ∧ ∀ i, X[time i]? = some (key (π i))

def AvoidsPattern {s n : ℕ} (π : Equiv.Perm (Fin s)) (X : List (Fin n)) : Prop :=
  ¬ ContainsPattern π X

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

def rotateUp {α : Type*} : BinaryTree α → List (Bool × α × BinaryTree α) → ℕ × BinaryTree α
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

def splitAt {α : Type*} [LinearOrder α] (x : α) (t : BinaryTree α) :
    BinaryTree α × BinaryTree α × ℕ × ℕ :=
  match descend x [] t with
  | none => (.nil, .nil, 0, 0)
  | some (subtree, frames) =>
      match rotateUp subtree frames with
      | (rotations, .node _ left right) => (left, right, (searchPath x t).length, rotations)
      | (_, .nil) => (.nil, .nil, 0, 0)

def RectangleEmpty {n : ℕ} (G : Finset (Fin n × ℤ)) (t : ℕ) (a x : Fin n) (bottom : ℤ) : Prop :=
  (x, bottom) ∈ G ∧ bottom < (t : ℤ) ∧
    ∀ p ∈ G, ((min a x ≤ p.1 ∧ p.1 ≤ max a x) ∧ bottom ≤ p.2 ∧ p.2 ≤ (t : ℤ)) → p = (x, bottom)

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

def treePoints {m : ℕ} (t : BinaryTree (Fin m)) : Finset (Fin m × ℤ) :=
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
        greedySplitCostFrom (G ∪ touched.image fun x => (x, (t : ℤ))) (insert a cut) (t + 1) rest

def colHeightBelow {n : ℕ} (G : Finset (Fin n × ℤ)) (u : Fin n) (t : ℤ) : ℤ :=
  ((G.filter fun p => p.1 = u ∧ p.2 < t).image Prod.snd).fold max 0 id

def WeaklyVisible {n : ℕ} (X : List (Fin n)) (G : Finset (Fin n × ℤ)) : Prop :=
  ∀ p ∈ G, ∃ (i : ℕ) (hi : i < X.length), p.2 = ((i + 1 : ℕ) : ℤ) ∧
    (p.1 ≠ X[i] → ∀ y : Fin n, min X[i] p.1 ≤ y ∧ y ≤ max X[i] p.1 →
      colHeightBelow G y p.2 ≤ colHeightBelow G p.1 p.2)

def IsStrictlyVisible {n : ℕ} (X : List (Fin n)) (G : Finset (Fin n × ℤ)) (p : Fin n × ℤ) : Prop :=
  (∀ (i : ℕ) (hi : i < X.length), p ≠ (X[i], ((i + 1 : ℕ) : ℤ))) ∧
    ∃ (i : ℕ) (hi : i < X.length), p.2 = ((i + 1 : ℕ) : ℤ) ∧ p.1 ≠ X[i] ∧
      0 < colHeightBelow G p.1 p.2 ∧
      ∀ y : Fin n, min X[i] p.1 ≤ y ∧ y ≤ max X[i] p.1 → y ≠ p.1 →
        colHeightBelow G y p.2 < colHeightBelow G p.1 p.2

noncomputable def strictlyVisible {n : ℕ} (X : List (Fin n)) (G : Finset (Fin n × ℤ)) :
    Finset (Fin n × ℤ) := by
  classical
  exact G.filter (IsStrictlyVisible X G)

def mirror {α : Type*} : BinaryTree α → BinaryTree α
  | .nil => .nil
  | .node key left right => .node key (mirror right) (mirror left)

def orient {α : Type*} (atMin : Bool) (t : BinaryTree α) : BinaryTree α :=
  if atMin then t else mirror t

def descendMin {α : Type*} :
    List (α × BinaryTree α) → BinaryTree α → Option (α × BinaryTree α × List (α × BinaryTree α))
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

-- The abstract has an inductive type of deque operations; these copies take its two
-- tests `isPush` and `isMin` as parameters instead.

section Deque

variable {O : Type*}

def dequeStep (isPush isMin : O → Bool) (op : O) (t : BinaryTree Unit) :
    ℕ × ℕ × BinaryTree Unit :=
  if isPush op then (1, 0, orient (isMin op) (.node () .nil (orient (isMin op) t)))
  else
    match descendMin [] (orient (isMin op) t) with
    | none => (0, 0, t)
    | some (endpoint, right, frames) =>
        let (rotations, splayed) := rotateMinUp (.node endpoint .nil right) frames
        (frames.length + 1, rotations, orient (isMin op) splayed.right)

def dequeCost (isPush isMin : O → Bool) : BinaryTree Unit → List O → ℕ
  | _, [] => 0
  | t, op :: ops =>
      (dequeStep isPush isMin op t).1 + dequeCost isPush isMin (dequeStep isPush isMin op t).2.2 ops

def dequeRotations (isPush isMin : O → Bool) : BinaryTree Unit → List O → ℕ
  | _, [] => 0
  | t, op :: ops =>
      (dequeStep isPush isMin op t).2.1 +
        dequeRotations isPush isMin (dequeStep isPush isMin op t).2.2 ops

def DequeLegal (isPush : O → Bool) : ℕ → List O → Prop
  | _, [] => True
  | size, op :: ops =>
      (isPush op = true ∨ 0 < size) ∧
        DequeLegal isPush (if isPush op then size + 1 else size - 1) ops

def dequeNext {n : ℕ} (isPush : O → Bool) (present : Finset (Fin n)) (o : O × Fin n) :
    Finset (Fin n) :=
  if isPush o.1 then insert o.2 present else present.erase o.2

def dequePresentBefore {n : ℕ} (isPush : O → Bool) (s : Finset (Fin n)) (ops : List (O × Fin n))
    (i : ℕ) : Finset (Fin n) :=
  (ops.take i).foldl (dequeNext isPush) s

def DequeAllowed {n : ℕ} (isPush isMin : O → Bool) (present : Finset (Fin n)) (o : O × Fin n) :
    Prop :=
  (o.2 ∈ present ↔ isPush o.1 = false) ∧
    (isMin o.1 = true → ∀ z ∈ insert o.2 present, o.2 ≤ z) ∧
    (isMin o.1 = false → ∀ z ∈ insert o.2 present, z ≤ o.2)

def DequeKeyedLegal {n : ℕ} (isPush isMin : O → Bool) :
    Finset (Fin n) → List (O × Fin n) → Prop
  | _, [] => True
  | present, o :: ops =>
      DequeAllowed isPush isMin present o ∧
        DequeKeyedLegal isPush isMin (dequeNext isPush present o) ops

def RemainsPresent {n : ℕ} (isPush : O → Bool) (s : Finset (Fin n)) (ops : List (O × Fin n))
    (x : Fin n) (lo : ℤ) (j : ℕ) : Prop :=
  lo < (j : ℤ) + 1 ∧ ∀ k ≤ j, lo < (k : ℤ) + 1 → x ∈ dequePresentBefore isPush s ops k

noncomputable def dequeGreedyRow {n : ℕ} (isPush : O → Bool) (s : Finset (Fin n))
    (ops : List (O × Fin n)) (i : ℕ) (G : Finset (Fin n × ℤ)) (a : Fin n) : Finset (Fin n) := by
  classical
  exact insert a (Finset.univ.filter fun x => ∃ d : ℤ,
    RemainsPresent isPush s ops a d i ∧ RemainsPresent isPush s ops x d i ∧
      RectangleEmpty G (i + 1) a x d)

noncomputable def dequeGreedyHistory {n : ℕ} (isPush : O → Bool) (s : Finset (Fin n))
    (H : Finset (Fin n × ℤ)) (ops : List (O × Fin n)) : ℕ → Finset (Fin n × ℤ)
  | 0 => H
  | i + 1 =>
      let G := dequeGreedyHistory isPush s H ops i
      if hi : i < ops.length then
        G ∪ (dequeGreedyRow isPush s ops i G ops[i].2).image fun x => (x, ((i + 1 : ℕ) : ℤ))
      else G

noncomputable def dequeGreedyCost {n : ℕ} (isPush : O → Bool) (s : Finset (Fin n))
    (H : Finset (Fin n × ℤ)) (ops : List (O × Fin n)) : ℕ :=
  ∑ i : Fin ops.length,
    (dequeGreedyRow isPush s ops i (dequeGreedyHistory isPush s H ops i) ops[i].2).card

end Deque

end Model

open BST

-- Trees

section Trees

variable {α : Type*}

theorem inorder_eq (t : BinaryTree α) : Model.inorder t = BST.inorder t := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [Model.inorder, BST.inorder, hl, hr]

theorem preorder_eq (t : BinaryTree α) : Model.preorder t = Snapshot.treePreorder t := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [Model.preorder, Snapshot.treePreorder, hl, hr]

theorem isPath_iff (t : BinaryTree α) : Model.IsPath t ↔ Traversal.IsPath t := by
  induction t with
  | nil => exact Iff.rfl
  | node a l r hl hr => simp [Model.IsPath, Traversal.IsPath, hl, hr]

theorem rotateRight_eq (t : BinaryTree α) : Model.rotateRight t = Deque.Splay.rotateRight t := by
  rcases t with _ | ⟨g, _ | ⟨p, a, b⟩, c⟩ <;> rfl

theorem rotateLeft_eq (t : BinaryTree α) : Model.rotateLeft t = Deque.Splay.rotateLeft t := by
  rcases t with _ | ⟨g, a, _ | ⟨p, b, c⟩⟩ <;> rfl

theorem searchPath_eq_of_searchPath? [LinearOrder α] {t : BinaryTree α} {x : α} {p : List α}
    (h : searchPath? t x = some p) : Model.searchPath x t = p := by
  induction t generalizing p with
  | nil => simp [searchPath?] at h
  | node a l r hl hr =>
    simp only [searchPath?] at h
    by_cases h1 : x < a
    · simp only [h1, ite_true] at h
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [Model.searchPath, h1, hl hq]
    · by_cases h2 : a < x
      · simp only [h1, h2, ite_true, ite_false] at h
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [Model.searchPath, h1, h2, hr hq]
      · simp only [h1, h2, ite_false, Option.some.injEq] at h
        simp [Model.searchPath, h1, h2, ← h]

end Trees

-- A tree that is a BST containing every key of `Fin n` has inorder `0, …, n - 1`.
theorem inorder_eq_finRange {n : ℕ} {t : BinaryTree (Fin n)} (hbst : Model.IsBST t)
    (hkeys : ∀ key : Fin n, key ∈ Model.inorder t) : BST.inorder t = List.finRange n := by
  rw [← inorder_eq]
  exact List.Pairwise.eq_of_mem_iff hbst (List.sortedLT_finRange n).pairwise
    (fun a => ⟨fun _ => List.mem_finRange a, fun _ => hkeys a⟩)

-- The certified tree of the internal development.
def toBSTree {n : ℕ} (t : BinaryTree (Fin n)) (hbst : Model.IsBST t)
    (hkeys : ∀ key : Fin n, key ∈ Model.inorder t) : BSTree n :=
  ⟨t, inorder_eq_finRange hbst hkeys⟩

theorem searchPath_eq {n : ℕ} (T : BSTree n) (x : Fin n) :
    Model.searchPath x T.tree = T.searchPath x :=
  searchPath_eq_of_searchPath? (T.searchPath?_eq_some_searchPath x)

theorem depth_eq {n : ℕ} (T : BSTree n) (x : Fin n) : Model.depth T.tree x = T.depth x := by
  simp [Model.depth, BSTree.depth, searchPath_eq]

-- Bottom-up splay searches

section Splay

open Traversal.Splay

variable {α : Type*}

def toTuple (f : Frame α) : Bool × α × BinaryTree α := (f.dir, f.entry, f.other)

theorem descend_eq [LinearOrder α] (x : α) (t : BinaryTree α) (fs : List (Frame α)) :
    Model.descend x (fs.map toTuple) t =
      (locate id x fs t).map fun s => (.node s.focus s.left s.right, s.frames.map toTuple) := by
  induction t generalizing fs with
  | nil => rfl
  | node a l r hl hr =>
    by_cases h1 : x < a
    · simpa [Model.descend, locate, h1, toTuple] using hl (⟨true, a, r⟩ :: fs)
    · by_cases h2 : a < x
      · simpa [Model.descend, locate, h1, h2, toTuple] using hr (⟨false, a, l⟩ :: fs)
      · simp [Model.descend, locate, h1, h2]

theorem rotateUp_eq : ∀ (t : BinaryTree α) (fs : List (Frame α)),
    Model.rotateUp t (fs.map toTuple) = Traversal.Splay.rotateUp t fs
  | t, [] => rfl
  | t, [⟨true, p, a⟩] => by
      simp [Model.rotateUp, Traversal.Splay.rotateUp, toTuple, rotateRight_eq]
  | t, [⟨false, p, a⟩] => by
      simp [Model.rotateUp, Traversal.Splay.rotateUp, toTuple, rotateLeft_eq]
  | t, ⟨pd, p, a⟩ :: ⟨gd, g, b⟩ :: fs => by
      have ih := fun u => rotateUp_eq u fs
      cases pd <;> cases gd <;>
        simp [Model.rotateUp, Traversal.Splay.rotateUp, toTuple, ih, rotateRight_eq,
          rotateLeft_eq, Model.attach, Frame.fill]

variable {n : ℕ}

theorem splay_eq (T : BSTree n) (x : Fin n) :
    Model.splay x T.tree = ((access T x).path.length - 1, (afterSearch T x).tree) := by
  have h := descend_eq x T.tree []
  rw [List.map_nil, locate_access] at h
  simp only [Model.splay, h, Option.map_some, rotateUp_eq, Spine.rotations_eq_after]
  rfl

theorem searchPath_length_eq (T : BSTree n) (x : Fin n) :
    (Model.searchPath x T.tree).length = (access T x).path.length := by
  rw [searchPath_eq, ← access_searchPath, List.length_reverse]

theorem splayCost_eq (T : BSTree n) (X : List (Fin n)) : Model.splayCost T.tree X = cost T X := by
  induction X generalizing T with
  | nil => rfl
  | cons x xs ih =>
    simp only [Model.splayCost, cost, splay_eq, searchPath_length_eq]
    exact congrArg _ (ih (afterSearch T x))

theorem splayRotations_eq (T : BSTree n) (X : List (Fin n)) :
    Model.splayRotations T.tree X = rotationCount T X := by
  induction X generalizing T with
  | nil => rfl
  | cons x xs ih =>
    simp only [Model.splayRotations, rotationCount, splay_eq, Spine.rotations_eq_after]
    exact congrArg _ (ih (afterSearch T x))

end Splay


-- Splay splits

section Split

open Traversal.Splay

variable {n : ℕ}

theorem map_id_tree {α : Type*} (t : BinaryTree α) : t.map id = t := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [BinaryTree.map, hl, hr]

theorem splitAt_ops (t : BinaryTree (Fin n)) (x : Fin n) :
    Split.Splay.op t x =
        ((Model.splitAt x t).1, (Model.splitAt x t).2.1, (Model.splitAt x t).2.2.1) ∧
      Split.Splay.rotationOp t x =
        ((Model.splitAt x t).1, (Model.splitAt x t).2.1, (Model.splitAt x t).2.2.2) := by
  have hd := descend_eq x t []
  rw [List.map_nil] at hd
  unfold Split.Splay.rotationOp Split.Splay.op Split.Splay.splitWithCost Model.splitAt
  rw [hd]
  cases hl : locate id x [] t with
  | none => simp
  | some s =>
    have hs := locate_searchPath id x [] t
    change _ = Option.map _ (searchPath? (BinaryTree.map id t) x) at hs
    rw [hl, map_id_tree] at hs
    have hp : searchPath? t x = some (s.path.map id).reverse := by
      cases hq : searchPath? t x with
      | none => simp [hq] at hs
      | some q => simp_all
    have hlen : (Model.searchPath x t).length = s.path.length := by
      rw [searchPath_eq_of_searchPath? hp]; simp
    simp only [Option.map_some, rotateUp_eq]
    rcases Traversal.Splay.rotateUp (BinaryTree.node s.focus s.left s.right) s.frames with ⟨k, _ | ⟨c, l, r⟩⟩
    · simp
    · simp [hlen]

theorem splitCost_eq_run (cost : BinaryTree (Fin n) → List (Fin n) → ℕ)
    (h0 : ∀ t, cost t [] = 0)
    (h1 : ∀ t x xs, cost t (x :: xs) =
      (let (left, right, visits, _) := Model.splitAt x t
       visits + cost left (xs.filter (· < x)) + cost right (xs.filter (x < ·))))
    (t : BinaryTree (Fin n)) (xs : List (Fin n)) :
    cost t xs = (Split.Forest.run Split.Splay.op (.component t) xs).2 := by
  fun_induction Split.splitTree xs generalizing t with
  | case1 => rw [h0]; rfl
  | case2 p xs ihl ihr =>
    rw [h1, Split.Forest.run_component_cons, (splitAt_ops t p).1]
    generalize Model.splitAt p t = A
    rcases A with ⟨l, r, v, k⟩
    dsimp only
    rw [ihl l, ihr r]
    exact Nat.add_assoc _ _ _

theorem splitRotations_eq_run (cost : BinaryTree (Fin n) → List (Fin n) → ℕ)
    (h0 : ∀ t, cost t [] = 0)
    (h1 : ∀ t x xs, cost t (x :: xs) =
      (let (left, right, _, rotations) := Model.splitAt x t
       rotations + cost left (xs.filter (· < x)) + cost right (xs.filter (x < ·))))
    (t : BinaryTree (Fin n)) (xs : List (Fin n)) :
    cost t xs = (Split.Forest.run Split.Splay.rotationOp (.component t) xs).2 := by
  fun_induction Split.splitTree xs generalizing t with
  | case1 => rw [h0]; rfl
  | case2 p xs ihl ihr =>
    rw [h1, Split.Forest.run_component_cons, (splitAt_ops t p).2]
    generalize Model.splitAt p t = A
    rcases A with ⟨l, r, v, k⟩
    dsimp only
    rw [ihl l, ihr r]
    exact Nat.add_assoc _ _ _

end Split

-- Geometric Greedy

section Greedy

variable {n : ℕ}

theorem rectangleEmpty_iff (G : History n) (t : ℕ) (a x : Fin n) (b : ℤ) :
    Model.RectangleEmpty G t a x b ↔ historyRectangleEmpty G t a x b :=
  Iff.rfl

theorem greedyRow_eq {G : History n} {h : HeightState n} {t : ℕ} (rep : Represents G h)
    (below : HistoryBelow G t) (a : Fin n) : Model.greedyRow G t a = touchSet h a := by
  ext x
  rw [mem_touchSet_iff_historyGeometricTouched rep below]
  unfold Model.greedyRow historyGeometricTouched
  by_cases hx : x = a <;> simp [hx, rectangleEmpty_iff]

theorem greedyCostFrom_eq : ∀ (X : List (Fin n)) (G : History n) (h : HeightState n) (t : ℕ),
    Represents G h → HistoryBelow G t →
      Model.greedyCostFrom G t X = traceCost (runFrom h t X).trace
  | [], _, _, _, _, _ => rfl
  | a :: X, G, h, t, rep, below => by
    have ih := greedyCostFrom_eq X (addRow G (touchSet h a) t) (updateHeights h (touchSet h a) t)
      (t + 1) (rep.addRow_updateHeights (rep.freshAt below)) (addRow_historyBelow_succ below)
    simp only [Model.greedyCostFrom, runFrom, greedyStep, traceCost_cons, greedyRow_eq rep below]
    exact congrArg _ ih

theorem represents_empty : Represents (∅ : History n) (emptyHeights n) :=
  ⟨by simp, fun _ hx => (hx rfl).elim⟩

theorem greedyCost_eq (X : List (Fin n)) : Model.greedyCost X = positiveRowCost X :=
  greedyCostFrom_eq X ∅ _ 1 represents_empty (by simp [HistoryBelow])

theorem treePoints_eq (T : BSTree n) : Model.treePoints T.tree = T.initialStack := by
  have hd : Model.depth T.tree = T.depth := funext (depth_eq T)
  ext ⟨k, r⟩
  simp only [Model.treePoints, hd, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, BSTree.mem_initialStack,
    BSTree.commonFloor, BSTree.topRow, BSTree.maxDepth]
  constructor
  · rintro ⟨key, row, ⟨h1, h2⟩, rfl, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨k, r, ⟨h1, h2⟩, rfl, rfl⟩

theorem greedyCostFromTree_eq (T : BSTree n) (X : List (Fin n)) :
    Model.greedyCostFrom (Model.treePoints T.tree) 1 X = positiveRowCostFrom T.initialHeights X := by
  rw [treePoints_eq]
  exact greedyCostFrom_eq X _ _ 1 T.represents_initialStack T.initialStack_historyBelow_one

theorem splitComponent_eq (cut : Finset (Fin n)) (a : Fin n) :
    Model.splitComponent cut a = Split.Greedy.active cut a := by
  ext y
  simp [Model.splitComponent, Split.Greedy.active, keyBetween]

theorem greedySplitCostFrom_eq : ∀ (xs : List (Fin n)) (G : History n) (h : HeightState n)
    (cut : Finset (Fin n)) (t : ℕ), Represents G h → HistoryBelow G t →
      Model.greedySplitCostFrom G cut t xs =
        ((Split.Greedy.rows h cut t xs).map fun r => r.marks.card).sum
  | [], _, _, _, _, _, _ => rfl
  | a :: xs, G, h, cut, t, rep, below => by
    have ih := greedySplitCostFrom_eq xs (addRow G (touchSet h a ∩ Split.Greedy.active cut a) t)
      (updateHeights h (touchSet h a ∩ Split.Greedy.active cut a) t) (insert a cut) (t + 1)
      (rep.addRow_updateHeights (rep.freshAt below)) (addRow_historyBelow_succ below)
    simp only [Model.greedySplitCostFrom, Split.Greedy.rows, Split.Greedy.restrictedMarks,
      greedyRow_eq rep below, splitComponent_eq, List.map_cons, List.sum_cons]
    exact congrArg _ ih

theorem greedySplitCost_eq (T : BSTree n) (xs : List (Fin n)) :
    Model.greedySplitCostFrom (Model.treePoints T.tree) ∅ 1 xs =
      Split.Greedy.cost T.initialHeights xs := by
  rw [treePoints_eq]
  exact greedySplitCostFrom_eq xs _ _ ∅ 1 T.represents_initialStack
    T.initialStack_historyBelow_one

end Greedy

-- Patterns and marked grids

section Snapshot

open Snapshot _root_.DynamicallySuboptimal.Geometry

variable {n : ℕ}

theorem avoidsPermutation_of {s : ℕ} {π : Equiv.Perm (Fin s)} {X : List (Fin n)}
    (h : Model.AvoidsPattern π X) : AvoidsPermutation π (initialGrid X) := by
  rintro ⟨r, c, hr, hc, hmem⟩
  have key : ∀ i, ∃ idx, ∃ hidx : idx < X.length,
      c (π i) = X[idx] ∧ r i = ((idx + 1 : ℕ) : ℤ) := by
    intro i
    obtain ⟨idx, hidx, he⟩ := mem_initialGrid_iff.mp (hmem i)
    exact ⟨idx, hidx, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩
  apply h
  refine ⟨fun i => (r i - 1).toNat, c, ?_, hc, ?_⟩
  · intro i j hij
    obtain ⟨a, _, _, ha⟩ := key i
    obtain ⟨b, _, _, hb⟩ := key j
    have := hr hij
    simp only
    omega
  · intro i
    obtain ⟨idx, hidx, hci, hri⟩ := key i
    have hidx' : (r i - 1).toNat = idx := by omega
    simp only [hidx', List.getElem?_eq_getElem hidx, hci]

-- The marked grid as a representative snapshot of the internal development.
def snapshotOf (X : List (Fin n)) (G : History n) (hv : Model.WeaklyVisible X G) :
    RepresentativeSnapshot X where
  grid := G
  row_bounds := fun p hp => by
    obtain ⟨i, hi, hrow, -⟩ := hv p hp
    omega
  weak_visibility := fun p hp hne => by
    obtain ⟨i, hi, hrow, hvis⟩ := hv p hp
    rw [accessColAt_eq_getElem X hi hrow] at hne ⊢
    exact fun y hy => hvis hne y hy

theorem strictlyVisible_subset (X : List (Fin n)) (G : History n) (hv : Model.WeaklyVisible X G) :
    Model.strictlyVisible X G ⊆ (snapshotOf X G hv).representatives := by
  classical
  intro p hp
  rw [RepresentativeSnapshot.mem_representatives]
  unfold Model.strictlyVisible at hp
  obtain ⟨hpG, hnot, i, hi, hrow, hne, hpos, hlt⟩ := Finset.mem_filter.mp hp
  refine ⟨hpG, ?_, ?_⟩
  · intro hmem
    obtain ⟨idx, hidx, he⟩ := mem_initialGrid_iff.mp hmem
    exact hnot idx hidx he
  · change StrictPreviousRecord G (accessColAt X p) p.1 p.2
    rw [accessColAt_eq_getElem X hi hrow]
    exact ⟨hne, hpos, hlt⟩

end Snapshot

-- Deques

section Deque

variable {O : Type*} (isPush isMin : O → Bool)

-- The internal deque operation with the same two tests.
def toOp (o : O) : Deque.Op :=
  match isPush o, isMin o with
  | true, true => .pushMin
  | true, false => .pushMax
  | false, true => .popMin
  | false, false => .popMax

theorem toOp_isPush (o : O) : (toOp isPush isMin o).isPush = isPush o := by
  cases h₁ : isPush o <;> cases h₂ : isMin o <;> simp [toOp, h₁, h₂, Deque.Op.isPush]

theorem toOp_isMin (o : O) : (toOp isPush isMin o).isMin = isMin o := by
  cases h₁ : isPush o <;> cases h₂ : isMin o <;> simp [toOp, h₁, h₂, Deque.Op.isMin]

theorem mirror_eq {α : Type*} (t : BinaryTree α) : Model.mirror t = Deque.Splay.mirror t := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [Model.mirror, Deque.Splay.mirror, hl, hr]

theorem orient_eq {α : Type*} (b : Bool) (t : BinaryTree α) :
    Model.orient b t = Deque.Splay.orient b t := by
  simp [Model.orient, Deque.Splay.orient, mirror_eq]

theorem descendMin_eq {α : Type*} (t : BinaryTree α) (fs : List (α × BinaryTree α)) :
    Model.descendMin fs t =
      (Deque.Splay.locateMin fs t).map fun s => (s.endpoint, s.right, s.frames) := by
  induction t generalizing fs with
  | nil => rfl
  | node a l r hl _ =>
    cases l with
    | nil => rfl
    | node b u v => exact hl ((a, r) :: fs)

theorem rotateMinUp_eq {α : Type*} : ∀ (t : BinaryTree α) (fs : List (α × BinaryTree α)),
    Model.rotateMinUp t fs = Deque.Splay.rotateMinUp t fs
  | t, [] => rfl
  | t, [(p, b)] => by simp [Model.rotateMinUp, Deque.Splay.rotateMinUp, rotateRight_eq]
  | t, (p, b) :: (g, c) :: fs => by
    simp [Model.rotateMinUp, Deque.Splay.rotateMinUp, rotateRight_eq, rotateMinUp_eq _ fs]

theorem dequeStep_eq (o : O) (t : BinaryTree Unit) :
    Model.dequeStep isPush isMin o t =
      ((Deque.Splay.step (toOp isPush isMin o) () t).path.length,
        (Deque.Splay.step (toOp isPush isMin o) () t).path.length - 1,
        (Deque.Splay.step (toOp isPush isMin o) () t).tree) := by
  unfold Model.dequeStep Deque.Splay.step Deque.Splay.stepWith
  rw [toOp_isPush, toOp_isMin]
  cases hp : isPush o
  · simp only [Bool.false_eq_true, ↓reduceIte, orient_eq, descendMin_eq]
    cases hs : Deque.Splay.locateMin [] (Deque.Splay.orient (isMin o) t) with
    | none => rfl
    | some s =>
      simp [rotateMinUp_eq, Deque.Splay.rotateMinUp_eq_rebuild, Deque.Splay.MinSpine.path,
        BinaryTree.right]
  · simp [orient_eq]

theorem dequeCost_eq (t : BinaryTree Unit) (ops : List O) :
    Model.dequeCost isPush isMin t ops = Deque.Splay.cost t (ops.map (toOp isPush isMin)) := by
  induction ops generalizing t with
  | nil => rfl
  | cons o ops ih => simp [Model.dequeCost, Deque.Splay.cost, dequeStep_eq, ih]

theorem dequeRotations_eq (t : BinaryTree Unit) (ops : List O) :
    Model.dequeRotations isPush isMin t ops =
      Deque.Splay.rotationCount t (ops.map (toOp isPush isMin)) := by
  rw [Deque.Splay.rotationCount_eq]
  induction ops generalizing t with
  | nil => rfl
  | cons o ops ih => simp [Model.dequeRotations, Deque.Splay.rotations, dequeStep_eq, ih]

theorem dequeLegal_iff (size : ℕ) (ops : List O) :
    Model.DequeLegal isPush size ops ↔ Deque.Legal size (ops.map (toOp isPush isMin)) := by
  induction ops generalizing size with
  | nil => exact Iff.rfl
  | cons o ops ih =>
    simp [Model.DequeLegal, Deque.Legal, Deque.Op.nextCount, toOp_isPush, ih]

-- The internal keyed operation.
def toKeyed {n : ℕ} (o : O × Fin n) : Deque.Op × Fin n := (toOp isPush isMin o.1, o.2)

variable {n : ℕ}

theorem next_eq (live : Finset (Fin n)) (o : O × Fin n) :
    Deque.Physical.next live (toKeyed isPush isMin o) = Model.dequeNext isPush live o := by
  simp [Deque.Physical.next, Model.dequeNext, toKeyed, toOp_isPush]

theorem before_eq (s : Finset (Fin n)) (ops : List (O × Fin n)) (k : ℕ) :
    Deque.Physical.before s (ops.map (toKeyed isPush isMin)) k =
      Model.dequePresentBefore isPush s ops k := by
  simp only [Deque.Physical.before, Model.dequePresentBefore, ← List.map_take, List.foldl_map,
    next_eq]

theorem remainsPresent_iff (s : Finset (Fin n)) (ops : List (O × Fin n)) (x : Fin n) (lo : ℤ)
    (j : ℕ) :
    Deque.Physical.Survives s (ops.map (toKeyed isPush isMin)) x lo j ↔
      Model.RemainsPresent isPush s ops x lo j := by
  simp only [Deque.Physical.Survives, Model.RemainsPresent, before_eq]

theorem row_eq (s : Finset (Fin n)) (ops : List (O × Fin n)) (i : ℕ) (G : History n)
    (a : Fin n) :
    Deque.Greedy.row s (ops.map (toKeyed isPush isMin)) i G a =
      Model.dequeGreedyRow isPush s ops i G a := by
  ext x
  rw [Deque.Greedy.mem_row]
  unfold Model.dequeGreedyRow
  simp [remainsPresent_iff, rectangleEmpty_iff]

theorem history_eq (s : Finset (Fin n)) (H : History n) (ops : List (O × Fin n)) :
    ∀ i, Deque.Greedy.past s H (ops.map (toKeyed isPush isMin)) i =
      Model.dequeGreedyHistory isPush s H ops i
  | 0 => rfl
  | i + 1 => by
    simp only [Deque.Greedy.past, Model.dequeGreedyHistory, history_eq s H ops i,
      List.length_map]
    split_ifs with hi
    · simp [addRow, rowPoints, row_eq, toKeyed]
    · rfl

theorem dequeGreedyCost_eq (s : Finset (Fin n)) (H : History n) (ops : List (O × Fin n)) :
    Deque.Greedy.cost s H (ops.map (toKeyed isPush isMin)) =
      Model.dequeGreedyCost isPush s H ops := by
  unfold Deque.Greedy.cost Model.dequeGreedyCost Deque.Greedy.touches
  exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _
    (fun i => by simp [history_eq, row_eq, toKeyed])

theorem legal_of (live : Finset (Fin n)) (ops : List (O × Fin n))
    (h : Model.DequeKeyedLegal isPush isMin live ops) :
    Deque.Physical.Legal live (ops.map (toKeyed isPush isMin)) := by
  induction ops generalizing live with
  | nil => trivial
  | cons o ops ih =>
    obtain ⟨⟨hm, hmin, hmax⟩, hrest⟩ := h
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simpa [toKeyed, toOp_isPush] using hm
    · simpa [toKeyed, toOp_isMin, Deque.Physical.live] using hmin
    · simpa [toKeyed, toOp_isMin, Deque.Physical.live] using hmax
    · rw [next_eq]
      exact ih _ hrest

theorem treeHistory_eq (s : Finset (Fin n)) (T : BSTree s.card) :
    Deque.Operations.treeHistory s T = Model.dequeTreePoints s T.tree := by
  unfold Deque.Operations.treeHistory Model.dequeTreePoints
  rw [treePoints_eq]

end Deque

-- Headline results for the model

section Results

open Snapshot _root_.DynamicallySuboptimal.Geometry

theorem weaklyVisible_linear (s b : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ)
      (X : List (Fin n)) (G : Finset (Fin n × ℤ)),
      X.length = n → Model.AvoidsPattern π X → Model.WeaklyVisible X G →
      G.card ≤ b * (Model.strictlyVisible X G).card → G.card ≤ C * n := by
  obtain ⟨C, hC⟩ :=
    RepresentativeSnapshot.exists_card_snapshot_le_mul_length_of_mul_profile_budget_of_length_eq
      s (b + 1) (by omega)
  refine ⟨C, fun π n X G hlen hA hv hG => ?_⟩
  let S := snapshotOf X G hv
  have hR : (Model.strictlyVisible X G).card ≤ S.representatives.card :=
    Finset.card_le_card (strictlyVisible_subset X G hv)
  have hu := S.card_representatives_le_length_add_twoDirectionProfile_one
  have hF := S.twoDirectionProfile_nonneg 1
  rw [hlen] at hu
  have hGR : (G.card : ℝ) ≤ b * (S.representatives.card : ℝ) := by
    exact_mod_cast hG.trans (by gcongr)
  have hb := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) b)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key : (S.grid.card : ℝ) ≤ ((b + 1 : ℕ) : ℝ) * (X.length + S.twoDirectionProfile 1) := by
    change (G.card : ℝ) ≤ _
    rw [hlen]
    push_cast
    nlinarith
  have := hC π n X S hlen (avoidsPermutation_of hA) key
  rwa [hlen] at this

theorem splay_patternAvoiding_linear (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ)
      (T : BinaryTree (Fin n)) (X : List (Fin n)),
      Model.IsBST T → (∀ key : Fin n, key ∈ Model.inorder T) →
      Model.IsPermutation X → Model.AvoidsPattern π X →
      Model.splayCost T X ≤ C * X.length := by
  obtain ⟨C, hC⟩ := Traversal.Splay.exists_cost_bound_of_avoidsPermutation s
  refine ⟨C, fun π n T X hT hk hX hA => ?_⟩
  rw [show T = (toBSTree T hT hk).tree from rfl, splayCost_eq]
  exact hC π _ X hX (avoidsPermutation_of hA)

theorem greedy_patternAvoiding_linear (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)),
      (∀ (n : ℕ) (X : List (Fin n)),
        Model.IsPermutation X → Model.AvoidsPattern π X →
          Model.greedyCost X ≤ C * X.length) ∧
      (∀ (n : ℕ) (T : BinaryTree (Fin n)) (X : List (Fin n)),
        Model.IsBST T → (∀ key : Fin n, key ∈ Model.inorder T) →
        Model.IsPermutation X → Model.AvoidsPattern π X →
        Model.greedyCostFrom (Model.treePoints T) 1 X ≤ C * X.length) := by
  obtain ⟨C, hC⟩ := PatternAvoidance.exists_ordinaryGreedy_linear_cost_of_avoidsPermutation s
  refine ⟨C, fun π => ⟨fun n X hX hA => ?_, fun n T X hT hk hX hA => ?_⟩⟩
  · rw [greedyCost_eq]
    exact (hC π).1 n X hX (avoidsPermutation_of hA)
  · rw [show T = (toBSTree T hT hk).tree from rfl, greedyCostFromTree_eq]
    exact (hC π).2 n _ X hX (avoidsPermutation_of hA)

theorem splay_search_rotations {n : ℕ} (T : BinaryTree (Fin n)) (X : List (Fin n))
    (hT : Model.IsBST T) (hkeys : ∀ key : Fin n, key ∈ Model.inorder T) :
    Model.splayCost T X = Model.splayRotations T X + X.length := by
  have h := Traversal.Splay.cost_eq_rotationCount_add_length (toBSTree T hT hkeys) X
  rwa [← splayCost_eq, ← splayRotations_eq] at h

theorem splay_traversal_linear :
    ∃ C : ℕ, ∀ (n : ℕ) (T U : BinaryTree (Fin n)),
      Model.IsBST T → (∀ key : Fin n, key ∈ Model.inorder T) →
      Model.IsBST U → (∀ key : Fin n, key ∈ Model.inorder U) →
      Model.splayCost T (Model.preorder U) ≤ C * n := by
  obtain ⟨C, hC⟩ := Traversal.Splay.exists_traversal_bound
  refine ⟨C, fun n T U hT hkT hU hkU => ?_⟩
  rw [show T = (toBSTree T hT hkT).tree from rfl, splayCost_eq, preorder_eq]
  exact hC _ (toBSTree U hU hkU)

theorem splay_path_linear :
    ∃ C : ℕ, ∀ (n : ℕ) (T U : BinaryTree (Fin n)),
      Model.IsBST T → (∀ key : Fin n, key ∈ Model.inorder T) →
      Model.IsBST U → (∀ key : Fin n, key ∈ Model.inorder U) → Model.IsPath U →
      Model.splayCost T (Model.preorder U) ≤ C * n := by
  obtain ⟨C, hC⟩ := Traversal.Splay.exists_path_bound
  refine ⟨C, fun n T U hT hkT hU hkU hP => ?_⟩
  rw [show T = (toBSTree T hT hkT).tree from rfl, splayCost_eq, preorder_eq]
  exact hC _ (toBSTree U hU hkU) ((isPath_iff U).mp hP)

theorem greedy_traversal_linear :
    ∃ C : ℕ, ∀ (n : ℕ) (T U : BinaryTree (Fin n)),
      Model.IsBST T → (∀ key : Fin n, key ∈ Model.inorder T) →
      Model.IsBST U → (∀ key : Fin n, key ∈ Model.inorder U) →
      Model.greedyCostFrom (Model.treePoints T) 1 (Model.preorder U) ≤ C * n := by
  obtain ⟨C, hC⟩ := Traversal.exists_ordinaryGreedy_traversal_bound
  refine ⟨C, fun n T U hT hkT hU hkU => ?_⟩
  rw [show T = (toBSTree T hT hkT).tree from rfl, greedyCostFromTree_eq, preorder_eq]
  exact hC _ (toBSTree U hU hkU)

theorem greedy_path_linear :
    ∃ C : ℕ, ∀ (n : ℕ) (T U : BinaryTree (Fin n)),
      Model.IsBST T → (∀ key : Fin n, key ∈ Model.inorder T) →
      Model.IsBST U → (∀ key : Fin n, key ∈ Model.inorder U) → Model.IsPath U →
      Model.greedyCostFrom (Model.treePoints T) 1 (Model.preorder U) ≤ C * n := by
  obtain ⟨C, hC⟩ := Traversal.exists_ordinaryGreedy_path_bound
  refine ⟨C, fun n T U hT hkT hU hkU hP => ?_⟩
  rw [show T = (toBSTree T hT hkT).tree from rfl, greedyCostFromTree_eq, preorder_eq]
  exact hC _ (toBSTree U hU hkU) ((isPath_iff U).mp hP)

theorem splay_split_linear (cost : ∀ n : ℕ, BinaryTree (Fin n) → List (Fin n) → ℕ)
    (h0 : ∀ (n : ℕ) (t : BinaryTree (Fin n)), cost n t [] = 0)
    (h1 : ∀ (n : ℕ) (t : BinaryTree (Fin n)) (x : Fin n) (xs : List (Fin n)),
      cost n t (x :: xs) =
        (let (left, right, visits, _) := Model.splitAt x t
         visits + cost n left (xs.filter (· < x)) + cost n right (xs.filter (x < ·)))) :
    ∃ C : ℕ, ∀ (n : ℕ) (T : BinaryTree (Fin n)) (xs : List (Fin n)),
      Model.IsBST T → (∀ key : Fin n, key ∈ Model.inorder T) → xs.Nodup →
      cost n T xs ≤ C * n := by
  obtain ⟨C, hC⟩ := Split.Splay.exists_split_bound
  refine ⟨C, fun n T xs hT hk hxs => ?_⟩
  rw [splitCost_eq_run (cost n) (h0 n) (h1 n)]
  exact hC (toBSTree T hT hk) xs hxs

theorem splay_split_rotations {n : ℕ} (cost : BinaryTree (Fin n) → List (Fin n) → ℕ)
    (h0 : ∀ t, cost t [] = 0)
    (h1 : ∀ t x xs, cost t (x :: xs) =
      (let (left, right, visits, _) := Model.splitAt x t
       visits + cost left (xs.filter (· < x)) + cost right (xs.filter (x < ·))))
    (rot : BinaryTree (Fin n) → List (Fin n) → ℕ)
    (r0 : ∀ t, rot t [] = 0)
    (r1 : ∀ t x xs, rot t (x :: xs) =
      (let (left, right, _, rotations) := Model.splitAt x t
       rotations + rot left (xs.filter (· < x)) + rot right (xs.filter (x < ·))))
    (T : BinaryTree (Fin n)) (xs : List (Fin n))
    (hT : Model.IsBST T) (hkeys : ∀ key : Fin n, key ∈ Model.inorder T) (hxs : xs.Nodup) :
    cost T xs = rot T xs + xs.length := by
  rw [splitCost_eq_run cost h0 h1, splitRotations_eq_run rot r0 r1]
  exact Split.Splay.cost_eq_rotations_add_length (toBSTree T hT hkeys) xs hxs

theorem greedy_split_linear :
    ∃ C : ℕ, ∀ (n : ℕ) (T : BinaryTree (Fin n)) (xs : List (Fin n)),
      Model.IsBST T → (∀ key : Fin n, key ∈ Model.inorder T) → xs.Nodup →
      Model.greedySplitCostFrom (Model.treePoints T) ∅ 1 xs ≤ C * n := by
  obtain ⟨C, hC⟩ := Split.Greedy.exists_split_bound
  refine ⟨C, fun n T xs hT hk hxs => ?_⟩
  rw [show T = (toBSTree T hT hk).tree from rfl, greedySplitCost_eq]
  exact hC _ xs hxs

theorem splay_deque_linear {O : Type*} (isPush isMin : O → Bool) :
    ∃ C : ℕ, ∀ (t : BinaryTree Unit) (ops : List O), Model.DequeLegal isPush t.numNodes ops →
      Model.dequeCost isPush isMin t ops ≤ C * (t.numNodes + ops.length) := by
  obtain ⟨C, hC⟩ := Deque.Splay.exists_cost_le_mul_nodes_add_length
  refine ⟨C, fun t ops hl => ?_⟩
  have h := hC t _ ((dequeLegal_iff isPush isMin _ ops).mp hl)
  rwa [List.length_map, ← dequeCost_eq] at h

theorem splay_deque_rotations_linear {O : Type*} (isPush isMin : O → Bool) :
    ∃ C : ℕ, ∀ (t : BinaryTree Unit) (ops : List O), Model.DequeLegal isPush t.numNodes ops →
      Model.dequeRotations isPush isMin t ops ≤ C * (t.numNodes + ops.length) := by
  obtain ⟨C, hC⟩ := Deque.Splay.exists_rotationCount_le_mul_nodes_add_length
  refine ⟨C, fun t ops hl => ?_⟩
  have h := hC t _ ((dequeLegal_iff isPush isMin _ ops).mp hl)
  rwa [List.length_map, ← dequeRotations_eq] at h

theorem greedy_deque_linear {O : Type*} (isPush isMin : O → Bool) :
    ∃ C : ℕ, ∀ (n : ℕ) (s : Finset (Fin n)) (T : BinaryTree (Fin s.card))
      (ops : List (O × Fin n)),
      Model.IsBST T → (∀ key : Fin s.card, key ∈ Model.inorder T) →
      Model.DequeKeyedLegal isPush isMin s ops →
      Model.dequeGreedyCost isPush s (Model.dequeTreePoints s T) ops ≤
        C * (s.card + ops.length) := by
  obtain ⟨C, hC⟩ := Deque.Greedy.exists_fromTree_cost_le_mul_initial_add_length
  refine ⟨C, fun n s T ops hT hk hl => ?_⟩
  have h := hC s (toBSTree T hT hk) _ (legal_of isPush isMin s ops hl)
  rwa [List.length_map, dequeGreedyCost_eq, treeHistory_eq] at h

end Results

end DynamicallySuboptimal.AbstractBridge
