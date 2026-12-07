import DynamicallySuboptimal.Deque.SplayDates
import DynamicallySuboptimal.Deque.LifetimeBasic

/-!
# Physical and stamped executions of bottom-up splay deque operations

A push installs one new root. A pop follows the indicated search path, uses
one rotation per edge to splay that endpoint, and drops the splayed root.
The cost is the number of vertices on each visited path, including the new
root on a push. The two interpretations of each word share the same shapes
and costs for every initial tree.
-/

namespace DynamicallySuboptimal.Deque.Splay

open DynamicallySuboptimal.BST

variable {α β : Type*}

def orient (atMin : Bool) (t : BinaryTree α) : BinaryTree α := if atMin then t else mirror t

@[simp] theorem orient_orient (d : Bool) (t : BinaryTree α) : orient d (orient d t) = t := by
  cases d <;> simp [orient]

@[simp] theorem map_orient (f : α → β) (d : Bool) (t : BinaryTree α) :
    (orient d t).map f = orient d (t.map f) := by cases d <;> simp [orient]

@[simp] theorem potential_orient (d : Bool) (t : BinaryTree (Entry α)) :
    potential (orient d t) = potential t := by cases d <;> simp [orient]

@[simp] theorem valid_orient (d : Bool) (t : BinaryTree (Entry α)) : Valid (orient d t) ↔ Valid t := by
  cases d <;> simp [orient]

@[simp] theorem older_orient (d : Bool) (t : BinaryTree (Entry α)) (now : ℕ) :
    Older now (orient d t) ↔ Older now t := by cases d <;> simp [orient]

@[simp] theorem mem_orient (d : Bool) (t : BinaryTree α) (a : α) : a ∈ orient d t ↔ a ∈ t := by
  cases d
  · change a ∈ inorder (mirror t) ↔ a ∈ inorder t
    simp
  · rfl

structure Visit (α : Type*) where
  path : List α
  tree : BinaryTree α
deriving Repr

def Visit.map (f : α → β) (v : Visit α) : Visit β := ⟨v.path.map f, v.tree.map f⟩

/-- Interpret the four deque operations; the two functions attached to a
zig-zig tell how to label its parent and grandparent. -/
def stepWith (p g : α → α) (op : Op) (fresh : α) (t : BinaryTree α) : Visit α :=
  if op.isPush then
    ⟨[fresh], orient op.isMin (.node fresh .nil (orient op.isMin t))⟩
  else
    match locateMin [] (orient op.isMin t) with
    | none => ⟨[], t⟩
    | some s => ⟨s.path, orient op.isMin (rebuild p g s.right s.frames)⟩

def step (op : Op) (fresh : α) (t : BinaryTree α) : Visit α := stepWith id id op fresh t

def stampedStep (op : Op) (fresh : α) (now : ℕ) (t : BinaryTree (Entry α)) : Visit (Entry α) :=
  stepWith (Entry.stamp now true) (Entry.stamp now false) op ⟨fresh, now, false⟩ t

theorem stampedStep_push (op : Op) (key : α) (now : ℕ) (t : BinaryTree (Entry α))
    (h : op.isPush = true) : stampedStep op key now t =
      ⟨[⟨key, now, false⟩], orient op.isMin (.node ⟨key, now, false⟩ .nil (orient op.isMin t))⟩ := by
  simp [stampedStep, stepWith, h]

theorem stampedStep_pop (op : Op) (key : α) (now : ℕ) (t : BinaryTree (Entry α))
    (h : op.isPush = false) {s : MinSpine (Entry α)} (hs : locateMin [] (orient op.isMin t) = some s) :
    stampedStep op key now t = ⟨s.path, orient op.isMin (s.stampedAfter now)⟩ := by
  simp [stampedStep, stepWith, h, hs, MinSpine.stampedAfter]

private theorem map_stepWith (f : α → β) (p g : α → α) (hp : ∀ a, f (p a) = f a)
    (hg : ∀ a, f (g a) = f a) (op : Op) (fresh : α) (t : BinaryTree α) :
    (stepWith p g op fresh t).map f = step op (f fresh) (t.map f) := by
  unfold step stepWith
  by_cases h : op.isPush = true
  · simp [h, Visit.map, BinaryTree.map]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [← map_orient, ← show [].map (mapFrame f) = [] from rfl, locateMin_map]
    cases hs : locateMin [] (orient op.isMin t) with
    | none => rfl
    | some s =>
      simp [Visit.map, MinSpine.map, map_rebuild f p g hp hg,
        MinSpine.path, mapFrame, Function.comp_def]

theorem map_stampedStep (f : α → β) (op : Op) (key : α) (now : ℕ) (t : BinaryTree (Entry α)) :
    (stampedStep op key now t).map (f ∘ Entry.key) = step op (f key) (t.map (f ∘ Entry.key)) :=
  map_stepWith (f ∘ Entry.key) (Entry.stamp now true) (Entry.stamp now false)
    (fun _ => rfl) (fun _ => rfl) op ⟨key, now, false⟩ t

/-- Search-path costs of the physical deque, which depends only on shape. -/
def cost (t : BinaryTree Unit) : List Op → ℕ
  | [] => 0
  | op :: ops => let v := step op () t; v.path.length + cost v.tree ops

/-- Rotation count of the same physical run. A push takes no rotations, and
a nonempty deletion rotates its endpoint up once per search-path edge. -/
def rotations (t : BinaryTree Unit) : List Op → ℕ
  | [] => 0
  | op :: ops => let v := step op () t; v.path.length - 1 + rotations v.tree ops

theorem rotations_le_cost (t : BinaryTree Unit) (ops : List Op) : rotations t ops ≤ cost t ops := by
  induction ops generalizing t with
  | nil => rfl
  | cons op ops ih => exact Nat.add_le_add (Nat.sub_le ..) (ih _)

theorem cost_append_le (t : BinaryTree Unit) (xs ys : List Op) : cost t xs ≤ cost t (xs ++ ys) := by
  induction xs generalizing t with
  | nil => exact Nat.zero_le _
  | cons x xs ih => exact Nat.add_le_add_left (ih _) _

def shape (t : BinaryTree α) : BinaryTree Unit := t.map fun _ => ()

def stampedRun (now : ℕ) (t : BinaryTree (Entry α)) : List (Op × α) → List (Visit (Entry α))
  | [] => []
  | (op,key) :: rows =>
    let v := stampedStep op key now t
    v :: stampedRun (now+1) v.tree rows

theorem stampedRun_cost (now : ℕ) (t : BinaryTree (Entry α)) (rows : List (Op × α)) :
    ((stampedRun now t rows).map fun v => v.path.length).sum = cost (shape t) (rows.map Prod.fst) := by
  induction rows generalizing now t with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨op,key⟩
    simp only [stampedRun, List.map_cons, List.sum_cons, cost, ih]
    have h := map_stampedStep (fun _ : α => ()) op key now t
    have hp := congrArg (fun v => v.path.length) h
    have ht := congrArg Visit.tree h
    simp only [Visit.map, List.length_map, Function.comp_def] at hp ht
    exact congrArg₂ (· + ·) hp (congrArg (fun u => cost u (rows.map Prod.fst)) ht)

theorem MinSpine.key_inorder_stamped (s : MinSpine (Entry α)) (now : ℕ) :
    (inorder s.before).map Entry.key = s.endpoint.key :: (inorder (s.stampedAfter now)).map Entry.key := by
  have he : (s.stampedAfter now).map Entry.key = (s.map Entry.key).after := s.map_stampedAfter id now
  have hp := (s.map Entry.key).inorder_before
  rw [MinSpine.map_before, ← he, inorder_map, inorder_map] at hp
  exact hp

/-- The length of the actual old-flag list is the quantity in the potential balance. -/
theorem length_filter_eligible (p : List (Entry α)) : (p.filter Entry.eligible).length = pathFlags p := by
  induction p with
  | nil => rfl
  | cons v vs ih => cases h : v.eligible <;> simp_all [pathFlags, Nat.add_comm]

end DynamicallySuboptimal.Deque.Splay
