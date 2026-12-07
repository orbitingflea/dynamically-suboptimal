import DynamicallySuboptimal.Deque.SplayStamp

/-! Structural path and label projections for the stamped splay execution. -/

namespace DynamicallySuboptimal.Deque.Splay

open DynamicallySuboptimal.BST

variable {α β γ : Type*}

/-- The bottom-up left search path, including both its endpoint and root. -/
def leftPath : BinaryTree α → List α
  | .nil => []
  | .node a l _ => leftPath l ++ [a]

theorem leftPath_plug (t : BinaryTree α) (fs : List (Frame α)) :
    leftPath (plug t fs) = leftPath t ++ fs.map Prod.fst := by
  induction fs generalizing t with
  | nil => simp [plug]
  | cons f fs ih => rcases f with ⟨a,r⟩; simp [plug, leftPath, ih]

@[simp] theorem MinSpine.leftPath_before (s : MinSpine α) : leftPath s.before = s.path := by
  simp [MinSpine.before, MinSpine.path, leftPath_plug, leftPath]

theorem mem_of_mem_leftPath {t : BinaryTree α} {a : α} (ha : a ∈ leftPath t) : a ∈ t := by
  induction t with
  | nil => simp [leftPath] at ha
  | node root l r hl _ =>
    simp only [leftPath, List.mem_append, List.mem_singleton] at ha
    exact mem_node_iff.mpr (ha.elim (fun h => Or.inl (hl h)) (fun h => Or.inr (Or.inl h)))

/-- Every live key strictly to the left of a vertex on the left spine is a
proper descendant of that vertex. Thus the old dates satisfy the ray bound,
with a positive tie forcing an eligible flag. The order projection also
supports maximum accesses by applying this lemma in the dual order. -/
theorem dominates_of_mem_leftPath [LinearOrder β] (key : α → β) {t : BinaryTree (Entry α)}
    (horder : (inorder t).Pairwise fun a b => key a.key < key b.key) (ht : Valid t)
    {a z : Entry α} (ha : a ∈ leftPath t) (hz : z ∈ t) (hlt : key z.key < key a.key) :
    Dominates a z := by
  induction t with
  | nil => simp at hz
  | node root l r hl _ =>
    have ⟨horderL,horderR,horderLR⟩ := List.pairwise_append.mp horder
    have hright := (List.pairwise_cons.mp horderR).1
    simp only [leftPath, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · have hltRoot := horderLR a (mem_of_mem_leftPath ha) root (by simp)
      apply hl horderL ht.1 ha
      rcases mem_node_iff.mp hz with h | rfl | h
      · exact h
      · exact (asymm hlt hltRoot).elim
      · exact (asymm (hright z h) (hlt.trans hltRoot)).elim
    · apply ht.2.2 z
      rcases mem_node_iff.mp hz with h | rfl | h
      · exact Or.inl h
      · exact (lt_irrefl _ hlt).elim
      · exact Or.inr h

@[simp] theorem inorder_map (f : α → β) (t : BinaryTree α) :
    inorder (t.map f) = (inorder t).map f := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [BinaryTree.map, hl, hr]

@[simp] theorem map_mirror (f : α → β) (t : BinaryTree α) :
    (mirror t).map f = mirror (t.map f) := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [BinaryTree.map, mirror, hl, hr]

@[simp] theorem map_map_tree (f : α → β) (g : β → γ) (t : BinaryTree α) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [BinaryTree.map, hl, hr]

def mapFrame (f : α → β) (fr : Frame α) : Frame β := (f fr.1, fr.2.map f)

def MinSpine.map (f : α → β) (s : MinSpine α) : MinSpine β :=
  ⟨f s.endpoint, s.right.map f, s.frames.map (mapFrame f)⟩

theorem map_plug (f : α → β) (t : BinaryTree α) (fs : List (Frame α)) :
    (plug t fs).map f = plug (t.map f) (fs.map (mapFrame f)) := by
  induction fs generalizing t with
  | nil => rfl
  | cons fr fs ih => rcases fr with ⟨a,r⟩; exact ih _

theorem map_rebuild (f : α → β) (p g : α → α) (hp : ∀ a, f (p a) = f a)
    (hg : ∀ a, f (g a) = f a) (t : BinaryTree α) (fs : List (Frame α)) :
    (rebuild p g t fs).map f = rebuild id id (t.map f) (fs.map (mapFrame f)) := by
  induction t, fs using rebuild.induct p g with
  | case1 t => rfl
  | case2 t a r => simp [rebuild, BinaryTree.map, hp, mapFrame]
  | case3 t a r b s fs ih =>
    simp only [rebuild, ih, List.map_cons, mapFrame, BinaryTree.map, id_eq, hp, hg]

@[simp] theorem MinSpine.map_before (f : α → β) (s : MinSpine α) :
    (s.map f).before = s.before.map f := (map_plug f (.node s.endpoint .nil s.right) s.frames).symm

@[simp] theorem MinSpine.map_path (f : α → β) (s : MinSpine α) :
    (s.map f).path = s.path.map f := by simp [MinSpine.map, MinSpine.path, mapFrame, Function.comp_def]

@[simp] theorem MinSpine.map_after (f : α → β) (s : MinSpine α) :
    (s.map f).after = s.after.map f := (map_rebuild f id id (fun _ => rfl) (fun _ => rfl) ..).symm

theorem MinSpine.map_stampedAfter (f : α → β) (s : MinSpine (Entry α)) (now : ℕ) :
    (s.stampedAfter now).map (f ∘ Entry.key) = (s.map (f ∘ Entry.key)).after :=
  map_rebuild (f ∘ Entry.key) (Entry.stamp now true) (Entry.stamp now false)
    (fun _ => rfl) (fun _ => rfl) s.right s.frames

theorem locateMin_map (f : α → β) (t : BinaryTree α) (fs : List (Frame α)) :
    locateMin (fs.map (mapFrame f)) (t.map f) = (locateMin fs t).map (MinSpine.map f) := by
  induction t generalizing fs with
  | nil => rfl
  | node a l r ih _ =>
    cases l with
    | nil => rfl
    | node b u v => exact ih ((a,r)::fs)

end DynamicallySuboptimal.Deque.Splay
