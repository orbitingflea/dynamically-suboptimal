import DynamicallySuboptimal.BST.Tree

/-!
# Bottom-up splaying and deleting an endpoint

The frames below list the ancestors of the minimum in bottom-up order, each
with the subtree hanging off the search path. Consecutive pairs perform
standard zig-zig steps. A final unpaired frame performs a zig.
-/

namespace DynamicallySuboptimal.Deque.Splay

open DynamicallySuboptimal.BST

variable {α β : Type*}

/-- Exchange the two sides throughout a tree. -/
def mirror : BinaryTree α → BinaryTree α
  | .nil => .nil
  | .node a l r => .node a (mirror r) (mirror l)

@[simp] theorem mirror_mirror (t : BinaryTree α) : mirror (mirror t) = t := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [mirror, hl, hr]

@[simp] theorem inorder_mirror (t : BinaryTree α) : inorder (mirror t) = (inorder t).reverse := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [mirror, hl, hr]

/-- A frame retains the visited ancestor and its off-path right subtree. -/
abbrev Frame (α : Type*) := α × BinaryTree α

/-- Reattach the frames without rotating. -/
def plug (t : BinaryTree α) : List (Frame α) → BinaryTree α
  | [] => t
  | (a,r) :: fs => plug (.node a t r) fs

/-- First splay the endpoint past each pair, then remove the endpoint. The
argument `t` is its right subtree before the next rotation. The two stamp
functions allow an instrumented execution to distinguish the parent from
the grandparent of each zig-zig. -/
def rebuild (parent grandparent : α → α) (t : BinaryTree α) : List (Frame α) → BinaryTree α
  | [] => t
  | [(a,r)] => .node (parent a) t r
  | (a,r) :: (b,s) :: fs => rebuild parent grandparent
      (.node (parent a) t (.node (grandparent b) r s)) fs

structure MinSpine (α : Type*) where
  endpoint : α
  right : BinaryTree α
  frames : List (Frame α)
deriving Repr

namespace MinSpine

def before (s : MinSpine α) : BinaryTree α := plug (.node s.endpoint .nil s.right) s.frames

def path (s : MinSpine α) : List α := s.endpoint :: s.frames.map Prod.fst

def after (s : MinSpine α) : BinaryTree α := rebuild id id s.right s.frames

end MinSpine

/-- Descend to the minimum, retaining its path for the bottom-up steps. -/
def locateMin (frames : List (Frame α)) : BinaryTree α → Option (MinSpine α)
  | .nil => none
  | .node a .nil r => some ⟨a,r,frames⟩
  | .node a (.node b l m) r => locateMin ((a,r) :: frames) (.node b l m)

theorem locateMin_before (t : BinaryTree α) (fs : List (Frame α)) {s : MinSpine α}
    (h : locateMin fs t = some s) : s.before = plug t fs := by
  induction t generalizing fs with
  | nil => simp [locateMin] at h
  | node a l r ih _ =>
    cases l with
    | nil =>
      simp [locateMin] at h
      subst s
      rfl
    | node b u v => exact ih ((a,r)::fs) h

theorem locateMin_node_isSome (a : α) (l r : BinaryTree α) (fs : List (Frame α)) :
    (locateMin fs (.node a l r)).isSome := by
  induction l generalizing a r fs with
  | nil => rfl
  | node b u v ih _ => exact ih b v ((a,r)::fs)

/-- Contents contributed by a bottom-up list of left-path frames. -/
def frameKeys : List (Frame α) → List α
  | [] => []
  | (a,r) :: fs => a :: (inorder r ++ frameKeys fs)

theorem inorder_plug (t : BinaryTree α) (fs : List (Frame α)) :
    inorder (plug t fs) = inorder t ++ frameKeys fs := by
  induction fs generalizing t with
  | nil => simp [plug, frameKeys]
  | cons p fs ih => rcases p with ⟨a,r⟩; simp [plug, frameKeys, ih]

theorem inorder_rebuild (t : BinaryTree α) (fs : List (Frame α)) :
    inorder (rebuild id id t fs) = inorder t ++ frameKeys fs := by
  induction t, fs using rebuild.induct (α := α) id id with
  | case1 t => simp [rebuild, frameKeys]
  | case2 t a r => simp [rebuild, frameKeys]
  | case3 t a r b s fs ih =>
    simp only [id_eq] at ih
    simp [rebuild, frameKeys, ih]

theorem MinSpine.inorder_before (s : MinSpine α) :
    inorder s.before = s.endpoint :: inorder s.after := by
  simp [MinSpine.before, MinSpine.after, inorder_plug, inorder_rebuild]

end DynamicallySuboptimal.Deque.Splay
