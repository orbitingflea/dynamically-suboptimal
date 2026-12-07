import DynamicallySuboptimal.Deque.SplayExecution
import DynamicallySuboptimal.Deque.LifetimeTrace

/-! Execution laws for a labelled deque operation on an arbitrary current splay tree. -/

namespace DynamicallySuboptimal.Deque.Splay

open DynamicallySuboptimal.BST

def keyList (t : BinaryTree (Entry ℤ)) : List ℤ := (inorder t).map Entry.key

structure OnKeys (t : BinaryTree (Entry ℤ)) (q : Finset ℤ) : Prop where
  sorted : ((inorder t).map Entry.key).Pairwise (· < ·)
  keys : ((inorder t).map Entry.key).toFinset = q

theorem OnKeys.mem_iff {t : BinaryTree (Entry ℤ)} {q : Finset ℤ} (h : OnKeys t q) {k : ℤ} :
    k ∈ q ↔ ∃ v ∈ t, v.key = k := by
  rw [← h.keys, List.mem_toFinset, List.mem_map]
  rfl

private def side (d : Bool) (k : ℤ) : ℤ := if d then k else -k

private theorem side_inj (d : Bool) {x y : ℤ} (h : side d x = side d y) : x = y := by
  cases d <;> simpa [side] using h

private theorem sorted_orient (d : Bool) (t : BinaryTree (Entry ℤ)) :
    (keyList (orient d t)).Pairwise (fun x y => side d x < side d y) ↔
    (keyList t).Pairwise (· < ·) := by
  cases d <;> simp [keyList, orient, side, List.map_reverse, List.pairwise_reverse]

private theorem set_orient (d : Bool) (t : BinaryTree (Entry ℤ)) :
    (keyList (orient d t)).toFinset = (keyList t).toFinset := by
  cases d <;> simp [keyList, orient, List.map_reverse]

private theorem nodup_orient (d : Bool) (t : BinaryTree (Entry ℤ)) {q : Finset ℤ} (h : OnKeys t q) :
    (keyList (orient d t)).Nodup := by
  exact ((sorted_orient d t).2 h.sorted).imp (fun h he => (lt_irrefl _ (he ▸ h)).elim)

private theorem endpoint_side {r : LifetimeRow} {m : ℕ} (h : EndpointData r m) {z : ℤ}
    (hz : z ∈ r.live) : side r.op.isMin r.key ≤ side r.op.isMin z := by
  cases he : r.op.isMin with
  | true => simpa [he,side] using h.min_le he z hz
  | false => simpa [he,side] using h.le_max he z hz

private theorem push_keys (d : Bool) (t u : BinaryTree (Entry ℤ)) (k : ℤ) (q : Finset ℤ)
    (h : OnKeys t q) (hf : k ∉ q) (hmin : ∀ z ∈ q, side d k ≤ side d z)
    (he : keyList (orient d u) = k :: keyList (orient d t)) : OnKeys u (insert k q) := by
  constructor
  · apply (sorted_orient d u).1
    rw [he, List.pairwise_cons]
    refine ⟨?_, (sorted_orient d t).2 h.sorted⟩
    intro z hz
    have hz' : z ∈ q := by
      rw [← h.keys]
      change z ∈ (keyList t).toFinset
      rw [← set_orient d t]
      simpa using hz
    exact lt_of_le_of_ne (hmin z hz') (fun e => hf (side_inj d e ▸ hz'))
  · change (keyList u).toFinset = _
    rw [← set_orient d u, he, List.toFinset_cons, set_orient]
    exact congrArg (insert k) h.keys

private theorem pop_keys (d : Bool) (t u : BinaryTree (Entry ℤ)) (k : ℤ) (q : Finset ℤ)
    (h : OnKeys t q) (he : keyList (orient d t) = k :: keyList (orient d u)) :
    OnKeys u (q.erase k) := by
  have ho := (sorted_orient d t).2 h.sorted
  rw [he, List.pairwise_cons] at ho
  constructor
  · exact (sorted_orient d u).1 ho.2
  · have hn : k ∉ (keyList (orient d u)).toFinset := by
      simpa only [List.mem_toFinset] using (fun hk => lt_irrefl _ (ho.1 k hk))
    have hs : (keyList (orient d t)).toFinset = q := (set_orient d t).trans h.keys
    change (keyList u).toFinset = _
    rw [← set_orient d u, ← hs, he, List.toFinset_cons, Finset.erase_insert hn]

/-- Certified local information used by the column-height and snapshot construction. -/
structure LocalStep (r : LifetimeRow) (now : ℕ) (t : BinaryTree (Entry ℤ)) : Prop where
  afterKeys : OnKeys (stampedStep r.op r.key now t).tree r.after
  valid : Valid (stampedStep r.op r.key now t).tree
  older : Older (now+1) (stampedStep r.op r.key now t).tree
  nodup : ((stampedStep r.op r.key now t).path.map Entry.key).Nodup
  live : ∀ e ∈ (stampedStep r.op r.key now t).path, e.key ∈ r.live
  request : r.key ∈ (stampedStep r.op r.key now t).path.map Entry.key
  survivor : ∀ e ∈ (stampedStep r.op r.key now t).tree,
    (r.op.isPush = true ∧ e.key = r.key ∧ e.date = now) ∨
    ∃ old ∈ t, old.key = e.key ∧ e.date =
      if e.key ∈ (stampedStep r.op r.key now t).path.map Entry.key then now else old.date
  dominates : ∀ v ∈ (stampedStep r.op r.key now t).path, v.key ≠ r.key →
    v ∈ t ∧ ∀ z ∈ t, z.key ≠ v.key → min r.key v.key ≤ z.key → z.key ≤ max r.key v.key →
      Dominates v z
  balance : 2 * (((stampedStep r.op r.key now t).path.filter Entry.eligible).length +
      potential (stampedStep r.op r.key now t).tree) ≤
      (stampedStep r.op r.key now t).path.length + 2 * potential t
  pushPath : r.op.isPush = true → (stampedStep r.op r.key now t).path = [⟨r.key,now,false⟩]

private theorem left_endpoint_is_request (r : LifetimeRow) {m : ℕ} (hd : EndpointData r m)
    (t : BinaryTree (Entry ℤ)) (hkeys : OnKeys t r.before) (hp : r.op.isPush = false)
    (s : MinSpine (Entry ℤ)) (hs : s.before = orient r.op.isMin t) : s.endpoint.key = r.key := by
  let d := r.op.isMin
  have he : keyList (orient d t) = s.endpoint.key :: (inorder s.after).map Entry.key := by
    rw [← hs]
    simp [keyList, s.inorder_before]
  have ho := (sorted_orient d t).2 hkeys.sorted
  rw [he, List.pairwise_cons] at ho
  have hset : (s.endpoint.key :: (inorder s.after).map Entry.key).toFinset = r.before := by
    rw [← he, set_orient]
    exact hkeys.keys
  have heLive : s.endpoint.key ∈ r.live := Finset.mem_insert_of_mem (hset ▸ by simp)
  have hrMem : r.key ∈ s.endpoint.key :: (inorder s.after).map Entry.key := by
    rw [← List.mem_toFinset, hset]
    exact hd.membership.mpr hp
  rcases List.mem_cons.mp hrMem with heq | htail
  · exact heq.symm
  · exact ((ho.1 _ htail).not_ge (endpoint_side hd heLive)).elim

private theorem exists_spine_of_member {α : Type*} {t : BinaryTree α} {v : α} (h : v ∈ t) :
    ∃ s, locateMin [] t = some s := by
  cases t with
  | nil => simp at h
  | node a l r => exact Option.isSome_iff_exists.mp (locateMin_node_isSome ..)

theorem stampedStep_local (r : LifetimeRow) (m now : ℕ) (t : BinaryTree (Entry ℤ))
    (hd : EndpointData r m) (hkeys : OnKeys t r.before) (hv : Valid t) (ho : Older now t) :
    LocalStep r now t := by
  have ⟨hv', ho'⟩ := stampedStep_valid r.op r.key now t hv ho
  have hbal := stampedStep_balance r.op r.key now t
  have hpush : r.op.isPush = true → (stampedStep r.op r.key now t).path = [⟨r.key,now,false⟩] :=
    fun hp => by rw [stampedStep_push _ _ _ _ hp]
  let d := r.op.isMin
  cases hp : r.op.isPush with
  | true =>
    have hf : r.key ∉ r.before := fun hk => by simpa [hp] using hd.membership.mp hk
    have hstep := stampedStep_push r.op r.key now t hp
    refine ⟨?_, hv', ho', ?_, ?_, ?_, ?_, ?_, hbal, hpush⟩
    · simp only [LifetimeRow.after, hp, ↓reduceIte]
      apply push_keys d _ _ _ _ hkeys hf (fun z hz => endpoint_side hd (Finset.mem_insert_of_mem hz))
      rw [hstep]
      simp [keyList, d]
    · simp [hstep]
    · intro e he
      simp [hstep] at he
      simp [he, LifetimeRow.live]
    · simp [hstep]
    · intro e he
      rw [hstep] at he ⊢
      rw [mem_orient, mem_node_iff] at he
      rcases he with hn | rfl | h
      · exact (not_mem_nil _ hn).elim
      · exact Or.inl ⟨hp, rfl, rfl⟩
      · have hm := (mem_orient ..).mp h
        have hne : e.key ≠ r.key := fun h' => hf (hkeys.mem_iff.mpr ⟨e, hm, h'⟩)
        exact Or.inr ⟨e, hm, rfl, by simp [hne]⟩
    · intro v hvp hn
      simp [hstep] at hvp
      exact (hn (hvp ▸ rfl)).elim
  | false =>
    obtain ⟨e,he,_⟩ := hkeys.mem_iff.mp (hd.membership.mpr hp)
    obtain ⟨s,hs⟩ := exists_spine_of_member ((mem_orient d t e).2 he)
    have hb : s.before = orient d t := MinSpine.before_eq_orient (op := r.op) hs
    have hend := left_endpoint_is_request r hd t hkeys hp s hb
    have hstep := stampedStep_pop r.op r.key now t hp hs
    have hnodup : (keyList s.before).Nodup := hb ▸ nodup_orient d t hkeys
    have hmem (v : Entry ℤ) (hv : v ∈ s.path) : v ∈ t := by
      apply (mem_orient d t v).1
      rw [← hb]
      exact mem_of_mem_leftPath (s.leftPath_before.symm ▸ hv)
    refine ⟨?_, hv', ho', ?_, ?_, ?_, ?_, ?_, hbal, hpush⟩
    · simp only [LifetimeRow.after, hp, Bool.false_eq_true, ↓reduceIte]
      apply pop_keys d _ _ _ _ hkeys
      rw [hstep]
      change keyList (orient d t) = _ :: keyList (orient d (orient d _))
      rw [orient_orient, ← hb, ← hend]
      exact s.key_inorder_stamped now
    · rw [hstep]
      exact s.nodup_path _ hnodup
    · intro v hpath
      rw [hstep] at hpath
      exact Finset.mem_insert_of_mem (hkeys.mem_iff.mpr ⟨v,hmem v hpath,rfl⟩)
    · simp [hstep, MinSpine.path, hend]
    · intro v hvNew
      rw [hstep] at hvNew ⊢
      obtain ⟨z,hz,heq,hdate⟩ := s.survivor_date now hnodup ((mem_orient ..).1 hvNew)
      exact Or.inr ⟨z, (mem_orient d t z).1 (hb ▸ hz), heq, hdate⟩
    · intro v hpath hne
      rw [hstep] at hpath
      have hm := hmem v hpath
      refine ⟨hm, ?_⟩
      intro z hz hneq hlo hhi
      have hside : side d z.key < side d v.key := by
        have hh := endpoint_side hd (Finset.mem_insert_of_mem (hkeys.mem_iff.mpr ⟨v, hm, rfl⟩))
        change side d r.key ≤ side d v.key at hh
        cases hdir : d <;> simp [hdir,side] at hh ⊢ <;> omega
      apply dominates_of_mem_leftPath (side d) (t := orient d t) _ ((valid_orient ..).2 hv) _
        ((mem_orient d t z).2 hz) hside
      · exact (List.pairwise_map (f := Entry.key) (R := fun x y => side d x < side d y)).mp
          ((sorted_orient d t).2 hkeys.sorted)
      · rw [← hb, s.leftPath_before]
        exact hpath

end DynamicallySuboptimal.Deque.Splay
