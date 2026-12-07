import DynamicallySuboptimal.Deque.MarkedColumns

namespace DynamicallySuboptimal.Deque

open DynamicallySuboptimal.Geometry Snapshot Splay BST

namespace DateColumns.RowEncoding

variable {n : ℕ} {c : DateColumns n} {r : LifetimeRow} (E : c.RowEncoding r)

private theorem survives {k : ℤ} (hk : k ∈ r.after) : k ≠ r.key ∨ r.op.isPush = true := by
  cases hp : r.op.isPush
  · exact Or.inl (by simpa [LifetimeRow.after, hp] using (Finset.mem_erase.mp
      (show k ∈ r.before.erase r.key by simpa [LifetimeRow.after, hp] using hk)).1)
  · exact Or.inr rfl

/-- The stamped tree continues to represent all positive heights whose keys
fit the new lifetime interval. The deletion column of an expelled key falls
outside that interval immediately. -/
theorem agrees_next {past : History n} {t rem : ℕ} {u u' : BinaryTree (Entry ℤ)}
    (h : c.Agrees past t (rem+1) u) (hb : HistoryBelow past t) (hd : EndpointData r rem)
    (path : List (Entry ℤ)) (hlive : ∀ e ∈ path, e.key ∈ r.live)
    (hr : r.key ∈ path.map Entry.key)
    (oldKeys : ∀ e ∈ u, e.key ∈ r.before)
    (newKeys : ∀ k, k ∈ r.after ↔ ∃ e ∈ u', e.key = k)
    (sameDate : ∀ e ∈ u', (r.op.isPush = true ∧ e.key = r.key ∧ e.date = t) ∨
      ∃ old ∈ u, old.key = e.key ∧
        e.date = if e.key ∈ path.map Entry.key then t else old.date) :
    c.Agrees (addRow past (E.record path).marks t) (t+1) rem u' := by
  have core_after {x : Fin n} {k : ℤ} (ha : c.address x = c.core k) (hk : k ∈ r.after) :
      x ∈ (E.record path).marks ↔ k ∈ path.map Entry.key := by
    rcases eq_or_ne k r.key with rfl | hne
    · have hp := (survives hk).resolve_left (not_not_intro rfl)
      have he : E.request = x := c.ordered.injective
        (E.request_address.trans ((E.birth_core hp).symm.trans ha.symm))
      obtain ⟨e, hem, hek⟩ := List.mem_map.mp hr
      exact ⟨fun _ => hr, fun _ => (E.mem_marks path).mpr ⟨e, hem, by rw [hek, E.column_endpoint, he]⟩⟩
    · exact E.core_mem_marks_iff path hlive ha hne
  constructor
  · intro x e he ha
    have hk := (newKeys e.key).mpr ⟨e,he,rfl⟩
    rw [colHeightBelow_add_visit hb]
    simp only [core_after ha hk]
    rcases sameDate _ he with ⟨_,heq,hdate⟩ | ⟨old,ho,heq,hdate⟩
    · rw [heq, ite_eq_left hr, hdate]
    · rw [hdate]
      split_ifs with hvis
      · rfl
      · exact h.1 x old ho (ha.trans (congrArg c.core heq).symm)
  · intro x hfit hpos
    rw [colHeightBelow_add_visit hb] at hpos
    split_ifs at hpos with hx
    · obtain ⟨e, he, rfl⟩ := (E.mem_marks _).mp hx
      have live := hlive _ he
      rw [E.decode live] at hfit
      have hk := (hd.next live).resolve_right (not_not_intro hfit)
      obtain ⟨z,hz,heq⟩ := (newKeys e.key).mp hk
      exact ⟨z,hz,(E.address_of_survivor live (survives hk)).trans (congrArg c.core heq).symm⟩
    · obtain ⟨old,ho,ha⟩ := h.2 x (hfit.mono (Nat.le_succ _)) hpos
      have hdec : c.address x / 2 = old.key := ha ▸ c.core_key old.key
      rw [hdec] at hfit
      have hk := (hd.next (Finset.mem_insert_of_mem (oldKeys _ ho))).resolve_right
        (not_not_intro hfit)
      obtain ⟨z,hz,heq⟩ := (newKeys old.key).mp hk
      exact ⟨z,hz,ha.trans (congrArg c.core heq).symm⟩

end DateColumns.RowEncoding
end DynamicallySuboptimal.Deque
