import DynamicallySuboptimal.Deque.LifetimePhysicalSpan
import DynamicallySuboptimal.Deque.MarkedColumns
import DynamicallySuboptimal.Geometry.Grid

/-! The split lifetime grid preserves the number of physical operation-row touches exactly. -/

namespace DynamicallySuboptimal.Deque.Physical

open Snapshot

variable {n : ℕ}

structure Lift (s : Finset (Fin n)) (ops : List (Op × Fin n)) (u : Finset ℤ)
    (rs : List LifetimeRow) : Prop where
  labeled : Labeled u rs
  same : Synchronized s ops u (rs.map fun r => (r.op,r.key))

namespace Lift

variable {s : Finset (Fin n)} {ops : List (Op × Fin n)} {u : Finset ℤ} {rs : List LifetimeRow}
variable (L : Lift s ops u rs)

include L in
theorem length_eq : ops.length = rs.length := by simpa using L.same.length_eq

def atOp (i : Fin rs.length) := ops[i.val]'(L.length_eq.symm ▸ i.isLt)

def activeKeys (i : Fin rs.length) := live (before s ops i) (L.atOp i)

include L in
theorem targetLive (i : Fin rs.length) :
    live (before u (rs.map fun r => (r.op,r.key)) i)
      ((rs.map fun r => (r.op,r.key))[i.val]'(by simp)) = rs[i].live := by
  rw [before_of_labeled L.labeled i i.isLt, List.getElem_map]
  rfl

noncomputable def label (i : Fin rs.length) : L.activeKeys i ≃o rs[i].live :=
  (L.same.rowEquiv i (L.length_eq.symm ▸ i.isLt)).trans
    (Set.orderIsoOfEq _ _ (congrArg (fun F : Finset ℤ => (F : Set ℤ)) (L.targetLive i)))

@[simp] theorem label_val (i : Fin rs.length) (x : L.activeKeys i) :
    (L.label i x).val = (L.same.rowEquiv i (L.length_eq.symm ▸ i.isLt) x).val := rfl

theorem label_endpoint (i : Fin rs.length) :
    (L.label i ⟨(L.atOp i).2, Finset.mem_insert_self ..⟩).val = rs[i].key := by
  exact (L.same.endpoint i (L.length_eq.symm ▸ i.isLt)).trans (by simp)

noncomputable def column (i : Fin rs.length) (x : L.activeKeys i) : Fin rs.length :=
  (L.labeled.rowEncoding i).column (L.label i x).val

theorem column_injective (i : Fin rs.length) : Function.Injective (L.column i) := by
  intro x y he
  apply (L.label i).injective
  exact Subtype.ext ((L.labeled.rowEncoding i).key_injective (L.label i x).property (L.label i y).property he)

theorem column_endpoint (i : Fin rs.length) :
    L.column i ⟨(L.atOp i).2, Finset.mem_insert_self ..⟩ = L.labeled.request i := by
  simp only [column, L.label_endpoint, DateColumns.RowEncoding.column_endpoint, Labeled.rowEncoding_request]

noncomputable def marks (i : Fin rs.length) (X : Finset (Fin n)) (hX : X ⊆ L.activeKeys i) :
    Finset (Fin rs.length) := X.attach.image fun x => L.column i ⟨x.val, hX x.property⟩

theorem mem_marks (i : Fin rs.length) {X : Finset (Fin n)} {hX : X ⊆ L.activeKeys i} {y : Fin rs.length} :
    y ∈ L.marks i X hX ↔ ∃ x : X, L.column i ⟨x.val, hX x.property⟩ = y := by simp [marks]

@[simp] theorem marks_card (i : Fin rs.length) (X : Finset (Fin n)) (hX : X ⊆ L.activeKeys i) :
    (L.marks i X hX).card = X.card := by
  unfold marks
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro a b h
  have he := L.column_injective i h
  exact Subtype.ext (congrArg (fun z : L.activeKeys i => z.val) he)

noncomputable def grid (X : Fin rs.length → Finset (Fin n)) (hX : ∀ i, X i ⊆ L.activeKeys i) :
    History rs.length := historyFromTrace ∅ 1 (List.ofFn fun i => L.marks i (X i) (hX i))

theorem mem_grid {X : Fin rs.length → Finset (Fin n)} {hX : ∀ i, X i ⊆ L.activeKeys i}
    {p : Point rs.length} :
    p ∈ L.grid X hX ↔ ∃ (i : Fin rs.length) (x : X i),
        p.1 = L.column i ⟨x.val, hX i x.property⟩ ∧ p.2 = (i.val : ℤ)+1 := by
  rw [grid, mem_historyFromTrace]
  simp only [Finset.notMem_empty, false_or, List.length_ofFn, List.getElem_ofFn, L.mem_marks,
    Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨i, hi, ⟨x, h⟩, hh⟩
    exact ⟨⟨i,hi⟩, x, h.symm, by simpa [add_comm] using hh⟩
  · rintro ⟨i, x, h, hh⟩
    exact ⟨i, i.isLt, ⟨x,h.symm⟩, by omega⟩

theorem grid_card (X : Fin rs.length → Finset (Fin n)) (hX : ∀ i, X i ⊆ L.activeKeys i) :
    (L.grid X hX).card = (List.ofFn fun i => (X i).card).sum := by
  rw [grid, card_historyFromTrace_empty, List.map_ofFn]
  simp [Function.comp_def]

end Lift
end DynamicallySuboptimal.Deque.Physical
