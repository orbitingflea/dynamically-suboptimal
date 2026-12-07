import DynamicallySuboptimal.Splay.Splay
import DynamicallySuboptimal.Deque.SplayRotations

/-! # Elementary rotations for general bottom-up splaying -/

namespace DynamicallySuboptimal.Traversal.Splay

open DynamicallySuboptimal.Deque.Splay (rotateLeft rotateRight)

variable {α : Type*}

/-- Execute a zig on the outermost single edge, or a zig-zig or zig-zag on
the next two bottom-up edges. Both zig-zigs rotate the grandparent first.
Both zig-zags rotate the parent first. -/
def rotateUp (t : BinaryTree α) : List (Frame α) → ℕ × BinaryTree α
  | [] => (0,t)
  | [⟨true,p,a⟩] => (1,rotateRight (.node p t a))
  | [⟨false,p,a⟩] => (1,rotateLeft (.node p a t))
  | p :: g :: fs =>
    let rotated := match p.dir, g.dir with
      | true, true => rotateRight (rotateRight (g.fill (p.fill t)))
      | false, false => rotateLeft (rotateLeft (g.fill (p.fill t)))
      | true, false => rotateLeft (g.fill (rotateRight (p.fill t)))
      | false, true => rotateRight (g.fill (rotateLeft (p.fill t)))
    let result := rotateUp rotated fs
    (2 + result.1, result.2)

/-- The shortcut which assembles both arms has the same result as executing
each physical rotation. Each original path edge contributes one rotation. -/
theorem rotateUp_eq_rebuild (x : α) (l r : BinaryTree α) (fs : List (Frame α)) :
    rotateUp (.node x l r) fs = (fs.length, rebuild (fun _ => id) x l r fs) := by
  induction l, r, fs using rebuild.induct (fun _ : Role => @id α) <;>
    simp_all [rotateUp, Frame.fill, rotateLeft, rotateRight,rebuild] <;> omega

theorem Spine.rotations_eq_after (s : Spine α) :
    rotateUp (.node s.focus s.left s.right) s.frames = (s.path.length - 1, s.after) := by
  simpa [Spine.path, Spine.after] using rotateUp_eq_rebuild s.focus s.left s.right s.frames

end DynamicallySuboptimal.Traversal.Splay
