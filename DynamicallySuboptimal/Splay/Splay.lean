import DynamicallySuboptimal.Deque.SplayPath

/-! # General bottom-up splay searches

Frames run from the requested key towards the root. A true direction means
that the search descended into the left child. Each double step below
performs the two standard rotations and keeps the requested key at the top
of the rotated subtree. The optional stamps record the role of each vertex
in the resulting search-path skeleton.
-/

namespace DynamicallySuboptimal.Traversal.Splay

open DynamicallySuboptimal.BST

variable {α β γ : Type*}

inductive Role where
  | root | leftArm | rightArm | leaf
deriving Repr, DecidableEq

structure Entry (α : Type*) where
  key : α
  date : ℕ
  role : Role
deriving Repr, DecidableEq

def Role.eligible : Role → Bool
  | .leaf => false
  | _ => true

def Entry.eligible (e : Entry α) : Bool := e.role.eligible
def Entry.stamp (now : ℕ) (role : Role) (e : Entry α) : Entry α :=
  ⟨e.key, now, role⟩

structure Frame (α : Type*) where
  dir : Bool
  entry : α
  other : BinaryTree α
deriving Repr

def Frame.fill (f : Frame α) (t : BinaryTree α) : BinaryTree α :=
  if f.dir then .node f.entry t f.other else .node f.entry f.other t

def plug (t : BinaryTree α) : List (Frame α) → BinaryTree α
  | [] => t
  | f :: fs => plug (f.fill t) fs

structure Spine (α : Type*) where
  focus : α
  left : BinaryTree α
  right : BinaryTree α
  frames : List (Frame α)
deriving Repr

def Spine.before (s : Spine α) := plug (.node s.focus s.left s.right) s.frames
def Spine.path (s : Spine α) := s.focus :: s.frames.map Frame.entry

/-- Ordered search with a bottom-up zipper. -/
def locate [LinearOrder β] (key : α → β) (x : β) (fs : List (Frame α)) :
    BinaryTree α → Option (Spine α)
  | .nil => none
  | .node a l r =>
    if x < key a then locate key x (⟨true, a, r⟩ :: fs) l
    else if key a < x then locate key x (⟨false, a, l⟩ :: fs) r
    else some ⟨a, l, r, fs⟩

theorem locate_before [LinearOrder β] (key : α → β) (x : β)
    (fs : List (Frame α)) (t : BinaryTree α) {s : Spine α}
    (h : locate key x fs t = some s) : s.before = plug t fs := by
  induction t generalizing fs with
  | nil => simp [locate] at h
  | node a l r hl hr =>
    simp only [locate] at h
    split at h
    · exact hl _ h
    split at h
    · exact hr _ h
    · cases h
      rfl

theorem locate_focus [LinearOrder β] (key : α → β) (x : β)
    (fs : List (Frame α)) (t : BinaryTree α) {s : Spine α}
    (h : locate key x fs t = some s) : key s.focus = x := by
  induction t generalizing fs with
  | nil => simp [locate] at h
  | node a l r hl hr =>
    simp only [locate] at h
    split at h
    · exact hl _ h
    split at h
    · exact hr _ h
    · cases h
      exact le_antisymm (by simpa using ‹¬ x < key a›) (by simpa using ‹¬ key a < x›)

theorem locate_searchPath [LinearOrder β] (key : α → β) (x : β)
    (fs : List (Frame α)) (t : BinaryTree α) :
    (locate key x fs t).map (fun s => (s.path.map key).reverse) =
      (searchPath? (t.map key) x).map (fun p => (fs.map (key ∘ Frame.entry)).reverse ++ p) := by
  induction t generalizing fs with
  | nil => rfl
  | node a l r hl hr =>
    simp only [locate, BinaryTree.map, searchPath?]
    split
    · rw [hl]
      simp [Function.comp_def]
    split
    · rw [hr]
      simp [Function.comp_def]
    · simp [Spine.path, Function.comp_def]

/-- Splay the distinguished vertex above the ancestor pairs; the two tree
arguments are its current left and right children. -/
def rebuild (stamp : Role → α → α) (x : α) (l r : BinaryTree α) : List (Frame α) → BinaryTree α
  | [] => .node (stamp .root x) l r
  | [⟨true, p, a⟩] => .node (stamp .root x) l (.node (stamp .rightArm p) r a)
  | [⟨false, p, a⟩] => .node (stamp .root x) (.node (stamp .leftArm p) a l) r
  | ⟨true, p, a⟩ :: ⟨true, g, b⟩ :: fs =>
    rebuild stamp x l (.node (stamp .rightArm p) r (.node (stamp .leaf g) a b)) fs
  | ⟨false, p, a⟩ :: ⟨false, g, b⟩ :: fs =>
    rebuild stamp x (.node (stamp .leftArm p) (.node (stamp .leaf g) b a) l) r fs
  | ⟨true, p, a⟩ :: ⟨false, g, b⟩ :: fs =>
    rebuild stamp x (.node (stamp .leftArm g) b l) (.node (stamp .rightArm p) r a) fs
  | ⟨false, p, a⟩ :: ⟨true, g, b⟩ :: fs =>
    rebuild stamp x (.node (stamp .leftArm p) a l) (.node (stamp .rightArm g) r b) fs

def Spine.after (s : Spine α) := rebuild (fun _ => id) s.focus s.left s.right s.frames

def Spine.stampedAfter (s : Spine (Entry α)) (now : ℕ) :=
  rebuild (Entry.stamp now) s.focus s.left s.right s.frames

/-- Number of disjoint double steps with opposite search directions. -/
def zigzags : List (Frame α) → ℕ
  | p :: g :: fs => (p.dir != g.dir).toNat + zigzags fs
  | _ => 0

def Spine.zigzags (s : Spine α) := Splay.zigzags s.frames

def Frame.map (f : α → β) (a : Frame α) : Frame β := ⟨a.dir, f a.entry, a.other.map f⟩

def Spine.map (f : α → β) (s : Spine α) : Spine β :=
  ⟨f s.focus, s.left.map f, s.right.map f, s.frames.map (Frame.map f)⟩

theorem rebuild_map (stamp : Role → α → α) (f : α → β)
    (h : ∀ role x, f (stamp role x) = f x) (x : α) (l r : BinaryTree α) (fs : List (Frame α)) :
    (rebuild stamp x l r fs).map f =
      rebuild (fun _ => id) (f x) (l.map f) (r.map f) (fs.map (Frame.map f)) := by
  induction l, r, fs using rebuild.induct stamp <;>
    simp_all [rebuild, Frame.map, BinaryTree.map]

theorem Spine.erase_stampedAfter (s : Spine (Entry α)) (now : ℕ) :
    (s.stampedAfter now).map Entry.key = (s.map Entry.key).after :=
  rebuild_map (Entry.stamp now) Entry.key (fun _ _ => rfl) _ _ _ _

theorem inorder_plug_congr (fs : List (Frame α)) {u v : BinaryTree α} (h : inorder u = inorder v) :
    inorder (plug u fs) = inorder (plug v fs) := by
  induction fs generalizing u v with
  | nil => exact h
  | cons f fs ih =>
    apply ih
    cases f with
    | mk dir a b => cases dir <;> simp [Frame.fill, h]

theorem inorder_rebuild (x : α) (l r : BinaryTree α) (fs : List (Frame α)) :
    inorder (rebuild (fun _ => id) x l r fs) = inorder (plug (.node x l r) fs) := by
  induction l, r, fs using rebuild.induct (fun _ : Role => @id α) <;>
    simp only [rebuild, id_eq, plug, Frame.fill, Bool.false_eq_true, ite_false, ite_true] <;>
    first | (simp) | (rename_i ih; simp only [id_eq] at ih; rw [ih]; apply inorder_plug_congr; simp)

theorem Spine.inorder_after (s : Spine α) : inorder s.after = inorder s.before :=
  inorder_rebuild _ _ _ _

end DynamicallySuboptimal.Traversal.Splay
