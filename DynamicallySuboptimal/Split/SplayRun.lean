import DynamicallySuboptimal.Split.Forest
import DynamicallySuboptimal.Split.SplayStep

/-! The dated forest follows the same splays as the ordinary forest. Its total
potential is additive across independent components; only the selected component
changes in a split. -/

namespace DynamicallySuboptimal.Split.Splay

open BST Snapshot DynamicallySuboptimal.Geometry Deque Traversal.Splay

variable {n : ℕ}

private abbrev DatedForest (n : ℕ) := Forest (Fin n) (BinaryTree (Entry (Fin n)))

private def eraseForest : DatedForest n → Forest (Fin n) (BinaryTree (Fin n))
  | .component t => .component (t.map Entry.key)
  | .cut p l r => .cut p (eraseForest l) (eraseForest r)

private def forestPotential : DatedForest n → ℕ
  | .component t => potential t
  | .cut _ l r => forestPotential l + forestPotential r

private def ContainsCut (x : Fin n) : DatedForest n → Prop
  | .component _ => False
  | .cut p l r => x = p ∨ ContainsCut x l ∨ ContainsCut x r

private def ValidForest (H : History n) (now : ℕ) (dom : Fin n → Prop) :
    DatedForest n → Prop
  | .component t => Component H now dom t
  | .cut p l r => ValidForest H now (fun y => dom y ∧ y < p) l ∧
      ValidForest H now (fun y => dom y ∧ p < y) r

private theorem untouched_forest {now : ℕ} {H : History n} (hb : HistoryBelow H now)
    (marks : Finset (Fin n)) (F : DatedForest n) (dom : Fin n → Prop)
    (valid : ValidForest H now dom F) (sep : ∀ y ∈ marks, ¬dom y) :
    ValidForest (addRow H marks now) (now+1) dom F := by
  induction F generalizing dom with
  | component t => exact Component.untouched valid hb marks sep
  | cut p l r il ir =>
    exact ⟨il _ valid.1 (fun y hy h => sep y hy h.1),
      ir _ valid.2 (fun y hy h => sep y hy h.1)⟩

private theorem forest_step {now : ℕ} {H : History n} (hb : HistoryBelow H now)
    (F : DatedForest n) (dom : Fin n → Prop) (x : Fin n)
    (valid : ValidForest H now dom F) (hx : dom x) (fresh : ¬ ContainsCut x F) :
    ∃ (row : MarkedRow n) (next : DatedForest n),
      row.request = x ∧ (∀ y ∈ row.marks, dom y) ∧
      Forest.step op (eraseForest F) x = (eraseForest next, row.marks.card) ∧
      RowFacts H now row ∧
      row.marks.card + 2 * forestPotential next ≤
        2 * forestPotential F + 32 * (1 + row.charged.card) ∧
      ValidForest (addRow H row.marks now) (now+1) dom next ∧
      (∀ y, ContainsCut y next → y = x ∨ ContainsCut y F) := by
  induction F generalizing dom with
  | component t =>
    obtain ⟨row,l,r,req,marks,step,facts,bal,vl,vr⟩ := Component.step valid hb hx
    refine ⟨row, .cut x (.component l) (.component r), req, marks, ?_, facts, bal, ⟨vl,vr⟩, ?_⟩
    · simp [eraseForest, Forest.step, step]
    · intro y hc
      simpa [ContainsCut] using hc
  | cut p l r il ir =>
    change ¬(x = p ∨ ContainsCut x l ∨ ContainsCut x r) at fresh
    rcases lt_trichotomy x p with xp | xp | px
    · obtain ⟨row,next,req,marks,step,facts,bal,vnext,keys⟩ :=
        il _ valid.1 ⟨hx,xp⟩ (fun h => fresh (Or.inr (Or.inl h)))
      have vr := untouched_forest hb row.marks r _ valid.2
        (fun y hy h => (asymm (marks y hy).2 h.2))
      refine ⟨row, .cut p next r, req, fun y hy => (marks y hy).1,
        ?_, facts, ?_, ⟨vnext,vr⟩, ?_⟩
      · simp [eraseForest, Forest.step, xp, step]
      · simp only [forestPotential]
        omega
      · intro y hc
        rcases hc with h | h | h
        · exact Or.inr (Or.inl h)
        · rcases keys y h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    · exact (fresh (Or.inl xp)).elim
    · obtain ⟨row,next,req,marks,step,facts,bal,vnext,keys⟩ :=
        ir _ valid.2 ⟨hx,px⟩ (fun h => fresh (Or.inr (Or.inr h)))
      have vl := untouched_forest hb row.marks l _ valid.1
        (fun y hy h => (asymm h.2 (marks y hy).2))
      refine ⟨row, .cut p l next, req, fun y hy => (marks y hy).1,
        ?_, facts, ?_, ⟨vl,vnext⟩, ?_⟩
      · simp [eraseForest, Forest.step, px, not_lt.mpr px.le, step]
      · simp only [forestPotential]
        omega
      · intro y hc
        rcases hc with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases keys y h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))

private theorem forest_rows (xs : List (Fin n)) (nd : xs.Nodup) (F : DatedForest n)
    (H : History n) (now : ℕ) (hb : HistoryBelow H now)
    (valid : ValidForest H now (fun _ => True) F)
    (fresh : ∀ x ∈ xs, ¬ ContainsCut x F) :
    ∃ rows : List (MarkedRow n), rows.map MarkedRow.request = xs ∧
      (rows.map (fun row => row.marks.card)).sum = (Forest.run op (eraseForest F) xs).2 ∧
      SearchCertificate H now (forestPotential F) rows := by
  induction xs generalizing F H now with
  | nil => exact ⟨[],rfl,rfl,trivial⟩
  | cons x xs ih =>
    obtain ⟨row,next,req,_,step,facts,bal,vnext,keys⟩ :=
      forest_step hb F _ x valid trivial (fresh x List.mem_cons_self)
    obtain ⟨notMem,tailnd⟩ := List.nodup_cons.mp nd
    obtain ⟨rows,reqs,cost,cert⟩ := ih tailnd next _ _ (addRow_historyBelow_succ hb) vnext
      (fun y hy h => (keys y h).elim (fun eq => notMem (eq ▸ hy))
        (fresh y (List.mem_cons_of_mem _ hy)))
    refine ⟨row :: rows, by simp [req,reqs], ?_, facts, forestPotential next, bal, cert⟩
    simp [Forest.run, step, cost]

/-- Count the vertices on the search paths inside the successive live components
of the given initial tree. Each split splays its pivot and removes the new root. -/
def cost (T : BSTree n) (xs : List (Fin n)) : ℕ :=
  (Forest.run op (.component T.tree) xs).2

theorem exists_certified_rows (T : BSTree n) (xs : List (Fin n)) (nd : xs.Nodup) :
    ∃ rows : List (MarkedRow n), rows.map MarkedRow.request = xs ∧
      (rows.map (fun row => row.marks.card)).sum = cost T xs ∧ SearchCertificate ∅ 1 0 rows := by
  have h := forest_rows xs nd (.component (Traversal.Splay.initial T.tree))
    ∅ 1 (historyBelow_empty _ _) (Component.initial T) (fun _ _ => id)
  simpa only [cost, eraseForest, initial_erase, forestPotential, potential_initial] using h

end DynamicallySuboptimal.Split.Splay
