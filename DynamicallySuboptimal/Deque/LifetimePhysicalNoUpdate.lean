import DynamicallySuboptimal.Deque.LifetimePhysicalSpan

namespace DynamicallySuboptimal.Deque.Physical

variable {α : Type*} [LinearOrder α]

/-- The last physical state determines every intervening state if there is no
update of this key strictly between the two row times. -/
theorem survives_of_no_update {s : Finset α} {ops : List (Op × α)} {x : α} (j : Fin ops.length)
    (lo : ℤ) (hlt : lo < (j.val:ℤ)+1) (hx : x ∈ before s ops j)
    (hno : ∀ k (hk : k < j.val), lo < (k:ℤ)+1 → (ops[k]'(by omega)).2 ≠ x) :
    Survives s ops x lo j := by
  refine ⟨hlt, fun k hkj hk => ?_⟩
  induction hkj using Nat.decreasingInduction with
  | self => exact hx
  | of_succ k hkj ih =>
    have hm := ih (by omega)
    rwa [before_succ _ _ _ (by omega), mem_next_of_ne (hno k hkj hk).symm] at hm

end DynamicallySuboptimal.Deque.Physical
