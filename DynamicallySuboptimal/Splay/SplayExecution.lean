import DynamicallySuboptimal.Splay.SplayAccounting
import DynamicallySuboptimal.Splay.SplayRotations
import DynamicallySuboptimal.Splay.SplayCounting
import DynamicallySuboptimal.Deque.LiftedDates

/-! # Repeated successful searches in a prescribed splay tree

The executable cost uses only ordered keys and bottom-up rotations. The
date-labelled execution has exactly the same searches and subsequent trees.
-/

namespace DynamicallySuboptimal.Traversal.Splay

open DynamicallySuboptimal.BST Snapshot DynamicallySuboptimal.Geometry Deque

variable {α β : Type*} {n : ℕ}

theorem locate_map [LinearOrder β] (key : α → β) (x : β) (t : BinaryTree α) (fs : List (Frame α)) :
    locate id x (fs.map (Frame.map key)) (t.map key) =
      (locate key x fs t).map (Spine.map key) := by
  induction t generalizing fs with
  | nil => rfl
  | node p l r hl hr =>
    simp only [BinaryTree.map, locate, id_eq]
    split
    · exact hl (⟨true,p,r⟩ :: fs)
    split
    · exact hr (⟨false,p,l⟩ :: fs)
    · rfl

private theorem locate_on_keys (key : α → Fin n) (x : Fin n) (t : BinaryTree α)
    (ht : inorder (t.map key) = List.finRange n) : (locate key x [] t).isSome := by
  let T : BSTree n := ⟨t.map key, ht⟩
  obtain ⟨p,hp⟩ := T.exists_searchPath?_eq_some x
  have hl := locate_searchPath key x [] t
  change searchPath? (t.map key) x = some p at hp
  rw [hp] at hl
  cases h : locate key x [] t <;> simp_all

private theorem map_id_tree (t : BinaryTree α) : t.map id = t := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [BinaryTree.map, hl, hr]

/-- The zipper for this successful search, with all ancestors in rotation order. -/
def access (T : BSTree n) (x : Fin n) : Spine (Fin n) :=
  (locate id x [] T.tree).get (locate_on_keys id x T.tree (by simpa [map_id_tree] using T.inorder_eq_finRange))

theorem locate_access (T : BSTree n) (x : Fin n) :
    locate id x [] T.tree = some (access T x) := (Option.some_get ..).symm

theorem access_before (T : BSTree n) (x : Fin n) : (access T x).before = T.tree :=
  locate_before _ _ _ _ (locate_access T x)

theorem access_searchPath (T : BSTree n) (x : Fin n) :
    (access T x).path.reverse = T.searchPath x := by
  have h := locate_searchPath id x [] T.tree
  rw [locate_access] at h
  simpa [map_id_tree, T.searchPath?_eq_some_searchPath x] using h

/-- The tree after the ordinary, unlabelled bottom-up splay. -/
def afterSearch (T : BSTree n) (x : Fin n) : BSTree n where
  tree := (access T x).after
  inorder_eq_finRange := by rw [Spine.inorder_after, access_before, T.inorder_eq_finRange]

/-- Total search-path visits, including each request, in the specified initial tree. -/
def cost (T : BSTree n) : List (Fin n) → ℕ
  | [] => 0
  | x :: xs => (access T x).path.length + cost (afterSearch T x) xs

/-- The number of elementary rotations performed by `rotateUp` on the actual
search paths. Each subsequent search starts in its predecessor's splayed tree. -/
def rotationCount (T : BSTree n) : List (Fin n) → ℕ
  | [] => 0
  | x :: xs =>
    let s := access T x
    (rotateUp (.node s.focus s.left s.right) s.frames).1 + rotationCount (afterSearch T x) xs

theorem cost_eq_rotationCount_add_length (T : BSTree n) (X : List (Fin n)) :
    cost T X = rotationCount T X + X.length := by
  induction X generalizing T with
  | nil => rfl
  | cons x xs ih =>
    rw [cost, rotationCount, Spine.rotations_eq_after, ih, List.length_cons]
    have hpos : 0 < (access T x).path.length := by simp [Spine.path]
    change _ + _ = (_ - 1 + _) + _
    omega

private theorem erased_access {u : BinaryTree (Entry (Fin n))} {T : BSTree n} {x : Fin n}
    {s : Spine (Entry (Fin n))} (he : u.map Entry.key = T.tree) (h : locate Entry.key x [] u = some s) :
    s.map Entry.key = access T x := by
  have m := locate_map Entry.key x u []
  rw [List.map_nil, he, locate_access, h] at m
  exact Option.some.inj m.symm

theorem certified_rows_of_steps
    (record : Spine (Entry (Fin n)) → MarkedRow n)
    (request : ∀ s, (record s).request = s.focus.key)
    (marks : ∀ s, (record s).marks = (s.path.map Entry.key).toFinset)
    (facts : ∀ {T : BinaryTree (Entry (Fin n))} {H : History n} {now : ℕ} {x} {s},
      inorder (T.map Entry.key) = List.finRange n → Valid T →
      (∀ e ∈ T, (e.date : ℤ) = colHeightBelow H e.key now) →
      locate Entry.key x [] T = some s → RowFacts H now (record s))
    (balance : ∀ (s : Spine (Entry (Fin n))) (now : ℕ), Valid s.before →
      (s.path.map Entry.key).Nodup → (record s).marks.card + 2 * potential (s.stampedAfter now) ≤
        2 * potential s.before + 32 * (1 + (record s).charged.card))
    (X : List (Fin n)) (T : BSTree n) (u : BinaryTree (Entry (Fin n))) (now : ℕ) (H : History n)
    (he : u.map Entry.key = T.tree) (hv : Valid u) (ho : Older now u) (hb : HistoryBelow H now)
    (hd : ∀ e ∈ u, (e.date : ℤ) = colHeightBelow H e.key now) :
    ∃ rows : List (MarkedRow n), rows.map MarkedRow.request = X ∧
      (rows.map (fun r => r.marks.card)).sum = cost T X ∧ SearchCertificate H now (potential u) rows := by
  induction X generalizing T u now H with
  | nil => exact ⟨[],rfl,rfl,trivial⟩
  | cons x xs ih =>
    have keys : inorder (u.map Entry.key) = List.finRange n := he ▸ T.inorder_eq_finRange
    obtain ⟨s,hl⟩ := Option.isSome_iff_exists.mp (locate_on_keys Entry.key x u keys)
    have old : s.before = u := locate_before _ _ _ _ hl
    have nd : ((inorder s.before).map Entry.key).Nodup := by
      rw [← DynamicallySuboptimal.Deque.Splay.inorder_map, old, he]
      exact T.inorder_nodup
    have pn := s.nodup_path Entry.key nd
    have card : (record s).marks.card = s.path.length := by
      rw [marks, List.toFinset_card_of_nodup pn, List.length_map]
    have eqAccess := erased_access he hl
    have next : (s.stampedAfter now).map Entry.key = (afterSearch T x).tree := by
      rw [Spine.erase_stampedAfter, eqAccess]
      rfl
    obtain ⟨valid,older⟩ := s.valid_stampedAfter now (old ▸ hv) (old ▸ ho)
    have dates : ∀ e ∈ s.stampedAfter now, (e.date : ℤ) =
        colHeightBelow (addRow H (record s).marks now) e.key (now + 1 : ℕ) := by
      intro e hm
      obtain ⟨z,hz,zk,eq⟩ := s.survivor_date now nd hm
      rw [eq, colHeightBelow_add_visit hb, marks]
      simp only [List.mem_toFinset]
      split_ifs
      · rfl
      · rw [← zk]; exact hd z (old ▸ hz)
    obtain ⟨rows,req,sum,cert⟩ := ih _ _ (now+1) _ next valid older (addRow_historyBelow_succ hb) dates
    refine ⟨record s :: rows, ?_, ?_, ?_⟩
    · rw [List.map_cons,request,locate_focus _ _ _ _ hl,req]
    · have hlen : s.path.length = (access T x).path.length := by
        rw [← eqAccess]
        simp [Spine.path,Spine.map]
      rw [List.map_cons, List.sum_cons, card,hlen,sum,cost]
    · exact ⟨facts keys hv hd hl, potential (s.stampedAfter now), old ▸ balance s now (old ▸ hv) pn, cert⟩

theorem initial_erase (t : BinaryTree α) : (initial t).map Entry.key = t := by
  induction t with
  | nil => rfl
  | node a l r hl hr =>
    exact congrArg₂ (BinaryTree.node a) hl hr

theorem initial_dates (t : BinaryTree (Fin n)) (e : Entry (Fin n)) (he : e ∈ initial t) :
    (e.date : ℤ) = colHeightBelow (∅ : History n) e.key 1 := by
  have h := (valid_initial t).2 e he
  simp [colHeightBelow, colRowsBelow]
  omega

end DynamicallySuboptimal.Traversal.Splay
