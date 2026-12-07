import DynamicallySuboptimal.Deque.LifetimePhysical
import Mathlib.Order.Hom.Set
import Mathlib.Order.Fin.Basic

/-! The increasing correspondence of the live sets identifies the same lifetime until its death. -/

namespace DynamicallySuboptimal.Deque.Physical

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

noncomputable def align (s : Finset α) (t : Finset β) (h : s.card = t.card) : s ≃o t :=
  (s.orderIsoOfFin rfl).symm.trans (t.orderIsoOfFin h.symm)

/-- Restrict the increasing correspondence to a pair of matching subsets. -/
private def restrict {s u : Finset α} {t v : Finset β} (f : s ≃o t) (hu : u ⊆ s) (hv : v ⊆ t)
    (h : ∀ a : s, a.val ∈ u ↔ (f a).val ∈ v) : u ≃o v where
  toFun a := ⟨(f ⟨a, hu a.property⟩).val, (h _).mp a.property⟩
  invFun b := ⟨(f.symm ⟨b, hv b.property⟩).val, (h _).mpr (by simp)⟩
  left_inv a := Subtype.ext (by simp)
  right_inv b := Subtype.ext (by simp)
  map_rel_iff' := by intro a b; exact f.map_rel_iff

theorem agrees_subsets {s u : Finset α} {t v : Finset β} (f : s ≃o t) (g : u ≃o v)
    (hu : u ⊆ s) (hv : v ⊆ t) (h : ∀ a : s, a.val ∈ u ↔ (f a).val ∈ v) (a : u) :
    (g a).val = (f ⟨a, hu a.property⟩).val := by
  have he : g = restrict f hu hv h := Subsingleton.elim _ _
  rw [he]
  rfl

theorem Allowed.card_live {s : Finset α} {o : Op × α} (h : Allowed s o) :
    (live s o).card = if o.1.isPush then s.card+1 else s.card := by
  cases hp : o.1.isPush with
  | true =>
    have hn : o.2 ∉ s := fun he => by simpa [hp] using h.membership.mp he
    simp [live, hn]
  | false => simp [live, h.membership.mpr hp]

theorem Allowed.endpoint {s : Finset α} {t : Finset β} {o : Op × α} {p : Op × β}
    (hs : Allowed s o) (ht : Allowed t p) (hop : o.1 = p.1)
    (f : live s o ≃o live t p) :
    (f ⟨o.2, Finset.mem_insert_self ..⟩).val = p.2 := by
  let x : live s o := ⟨o.2, Finset.mem_insert_self ..⟩
  let y : live t p := ⟨p.2, Finset.mem_insert_self ..⟩
  change (f x).val = y.val
  apply Subtype.ext_iff.mp
  cases hm : o.1.isMin with
  | true =>
    apply le_antisymm
    · have hx : x ≤ f.symm y := hs.min_le hm _ (f.symm y).property
      simpa using f.monotone hx
    · exact ht.min_le (hop ▸ hm) _ (f x).property
  | false =>
    apply le_antisymm
    · exact ht.le_max (hop ▸ hm) _ (f x).property
    · have hx : f.symm y ≤ x := hs.le_max hm _ (f.symm y).property
      simpa using f.monotone hx

theorem Allowed.eq_endpoint_iff {s : Finset α} {t : Finset β} {o : Op × α} {p : Op × β}
    (hs : Allowed s o) (ht : Allowed t p) (hop : o.1 = p.1) (f : live s o ≃o live t p)
    (x : live s o) : x.val = o.2 ↔ (f x).val = p.2 := by
  rw [← hs.endpoint ht hop f, ← Subtype.ext_iff, f.injective.eq_iff, Subtype.ext_iff]

private theorem Allowed.before_mem {s : Finset α} {o : Op × α} (h : Allowed s o)
    (x : live s o) : x.val ∈ s ↔ x.val ≠ o.2 ∨ o.1.isPush = false := by
  obtain he | hx := Finset.mem_insert.mp x.property
  · simp [he, h.membership]
  · exact iff_of_true hx (by by_cases he : x.val = o.2
                             · exact Or.inr (h.membership.mp (he ▸ hx))
                             · exact Or.inl he)

theorem next_mem {s : Finset α} {o : Op × α} (x : live s o) :
    x.val ∈ next s o ↔ x.val ≠ o.2 ∨ o.1.isPush = true := by
  cases hp : o.1.isPush with
  | true => simp [next, hp, show x.val ∈ insert o.2 s from x.property]
  | false =>
    simp [next, hp]
    have hx := Finset.mem_insert.mp x.property
    grind

theorem next_subset_live (s : Finset α) (o : Op × α) : next s o ⊆ live s o := by
  unfold next live
  split
  · exact Finset.Subset.rfl
  · exact (Finset.erase_subset ..).trans (Finset.subset_insert ..)

/-- The physical-to-signed row correspondence agrees with the incoming correspondence
on every previously present key, including the key deleted on this row. -/
theorem Allowed.agrees_before {s : Finset α} {t : Finset β} {o : Op × α} {p : Op × β}
    (hs : Allowed s o) (ht : Allowed t p) (hop : o.1 = p.1)
    (f : live s o ≃o live t p) (g : s ≃o t) (x : s) :
    (g x).val = (f ⟨x, Finset.mem_insert_of_mem x.property⟩).val := by
  apply agrees_subsets f g (Finset.subset_insert ..) (Finset.subset_insert ..)
  intro x
  rw [hs.before_mem, ht.before_mem, hop]
  exact or_congr (hs.eq_endpoint_iff ht hop f x).not Iff.rfl

end DynamicallySuboptimal.Deque.Physical
