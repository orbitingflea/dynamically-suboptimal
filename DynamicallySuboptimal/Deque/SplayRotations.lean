import DynamicallySuboptimal.Deque.SplayRun

/-! Relating the endpoint rebuild to individual elementary splay rotations. -/

namespace DynamicallySuboptimal.Deque.Splay

variable {α : Type*}

/-- The right rotation `g(p(A,B),C) ↦ p(A,g(B,C))`. -/
def rotateRight : BinaryTree α → BinaryTree α
  | .node g (.node p a b) c => .node p a (.node g b c)
  | t => t

/-- The matching left rotation. -/
def rotateLeft : BinaryTree α → BinaryTree α
  | .node g a (.node p b c) => .node p (.node g a b) c
  | t => t

/-- Run the standard bottom-up algorithm on the actual tree of each zig or
zig-zig and count the rotations. The returned tree still contains the
splayed endpoint at its root. -/
def rotateMinUp (t : BinaryTree α) : List (Frame α) → ℕ × BinaryTree α
  | [] => (0,t)
  | [(p,b)] => (1, rotateRight (.node p t b))
  | (p,b) :: (g,c) :: fs =>
    let v := rotateMinUp (rotateRight (rotateRight (.node g (.node p t b) c))) fs
    (2 + v.1, v.2)

/-- Executing ordinary elementary rotations gives exactly the compressed
rebuild, with one rotation for each originally traversed edge. -/
theorem rotateMinUp_eq_rebuild (a : α) (t : BinaryTree α) (fs : List (Frame α)) :
    rotateMinUp (.node a .nil t) fs = (fs.length, .node a .nil (rebuild id id t fs)) := by
  induction t, fs using rebuild.induct (α := α) id id with
  | case1 t => rfl
  | case2 t p b => rfl
  | case3 t p b g c fs ih =>
    simp only [id_eq] at ih
    simp [rotateMinUp, rotateRight, ih, rebuild]
    omega

/-- Physical operations interpreted directly by individual rotations. The
first component counts rotations only. Deleting the splayed root retains its
right child in the oriented tree. -/
def rotationStep (op : Op) (key : α) (t : BinaryTree α) : ℕ × BinaryTree α :=
  if op.isPush then (0, orient op.isMin (.node key .nil (orient op.isMin t)))
  else
    match locateMin [] (orient op.isMin t) with
    | none => (0,t)
    | some s =>
      let v := rotateMinUp (.node s.endpoint .nil s.right) s.frames
      (v.1, orient op.isMin (match v.2 with
        | .nil => .nil
        | .node _ _ r => r))

theorem rotationStep_eq (op : Op) (key : α) (t : BinaryTree α) :
    rotationStep op key t = ((step op key t).path.length - 1, (step op key t).tree) := by
  cases hp : op.isPush
  · cases hs : locateMin [] (orient op.isMin t) <;>
      simp [rotationStep, step, stepWith, hp, hs, rotateMinUp_eq_rebuild, MinSpine.path]
  · simp [rotationStep, step, stepWith, hp]

/-- Total count obtained by executing the rotations, with no reference to
search-path lengths in its definition. -/
def rotationCount (t : BinaryTree Unit) : List Op → ℕ
  | [] => 0
  | op :: ops =>
    let v := rotationStep op () t
    v.1 + rotationCount v.2 ops

theorem rotationCount_eq (t : BinaryTree Unit) (ops : List Op) :
    rotationCount t ops = rotations t ops := by
  induction ops generalizing t with
  | nil => rfl
  | cons op ops ih => simp [rotationCount, rotations, rotationStep_eq, ih]

theorem rotationCount_le_cost (t : BinaryTree Unit) (ops : List Op) :
    rotationCount t ops ≤ cost t ops := rotationCount_eq t ops ▸ rotations_le_cost t ops

end DynamicallySuboptimal.Deque.Splay
