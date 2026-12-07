import DynamicallySuboptimal.Deque.LifetimePhysicalMap

namespace DynamicallySuboptimal.Deque.Physical

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Presence at every state between a lower time and the upper operation. -/
def Survives (s : Finset α) (ops : List (Op × α)) (x : α) (lo : ℤ) (j : ℕ) : Prop :=
  lo < (j:ℤ)+1 ∧ ∀ k ≤ j, lo < (k:ℤ)+1 → x ∈ before s ops k

theorem mem_next_of_ne {s : Finset α} {o : Op × α} {x : α} (hne : x ≠ o.2) :
    x ∈ next s o ↔ x ∈ s := by unfold next; split <;> simp [hne]

namespace Synchronized

variable {s : Finset α} {ops : List (Op × α)} {t : Finset β} {ps : List (Op × β)}
variable (h : Synchronized s ops t ps)

/-- A point on the lower operation row may be an insertion. Its image is
still the same signed key when the corresponding active rectangle closes. -/
theorem row_to_upper {x : α} {lo : ℤ} {i j : ℕ} (hij : i < j) (hj : j < ops.length)
    (hlo : lo ≤ (i:ℤ)+1) (hx : Survives s ops x lo j)
    (hxi : x ∈ live (before s ops i) (ops[i]'(by omega))) :
    (h.rowEquiv i (by omega) ⟨x,hxi⟩).val =
      (h.stateEquiv j ⟨x, hx.2 j le_rfl hx.1⟩).val := by
  apply Eq.trans (h.continuous i j hij hj (fun k hki hkj => hx.2 k hkj (by omega)) hxi
    (Finset.mem_insert_of_mem (hx.2 j le_rfl hx.1)))
  exact (h.agrees_before j hj _).symm

include h in
protected theorem symm : Synchronized t ps s ops := ⟨h.right, h.left, h.size.symm, h.shape.symm⟩

end Synchronized
end DynamicallySuboptimal.Deque.Physical
