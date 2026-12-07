import DynamicallySuboptimal.Deque.TraceCounting
import DynamicallySuboptimal.Deque.LifetimeTrace
import DynamicallySuboptimal.Deque.SplayPath

/-! Reading splay dates on the live part of a row in the lifetime permutation. -/

namespace DynamicallySuboptimal.Deque

open Snapshot DynamicallySuboptimal.Geometry BST Splay

variable {n : ℕ}

/-- The signed key of a lifetime occupies addresses `2*k` and `2*k+1`. -/
structure DateColumns (n : ℕ) where
  address : Fin n → ℤ
  ordered : StrictMono address
  core : ℤ → ℤ
  core_bounds (k : ℤ) : 2*k ≤ core k ∧ core k ≤ 2*k+1

namespace DateColumns

variable (c : DateColumns n)

/-- In the remaining interval, the only columns with positive height are the
first columns of live lifetimes. Their heights equal the stamps in the tree. -/
def Agrees (past : History n) (t rem : ℕ) (u : BinaryTree (Entry ℤ)) : Prop :=
  (∀ x e, e ∈ u → c.address x = c.core e.key → colHeightBelow past x t = e.date) ∧
  (∀ x, Fits (c.address x / 2) rem → 0 < colHeightBelow past x t →
    ∃ e ∈ u, c.address x = c.core e.key)

theorem agrees_empty (t rem : ℕ) (u : BinaryTree (Entry ℤ)) (hz : ∀ e ∈ u, e.date = 0) :
    c.Agrees ∅ t rem u := by
  have hh (x : Fin n) : colHeightBelow ∅ x t = 0 := by
    simp [colHeightBelow, colRowsBelow]
  exact ⟨fun x e he _ => by simp [hh, hz _ he], fun x _ hp => by simp [hh] at hp⟩

theorem core_key (k : ℤ) : c.core k / 2 = k := by
  have h := c.core_bounds k
  omega

/-- The numerical interval of keys on the closed request ray. This permits an
unused twin column and either choice of endpoint. -/
theorem key_range {a x z : Fin n} {k v : ℤ} (hk : c.address a / 2 = k)
    (hv : c.address x = c.core v) (hz : keyBetween a x z) :
    min k v ≤ c.address z / 2 ∧ c.address z / 2 ≤ max k v := by
  have hx : c.address x / 2 = v := hv ▸ c.core_key v
  rcases le_total a x with hal | hal
  · rw [keyBetween, min_eq_left hal, max_eq_right hal] at hz
    have h₁ := c.ordered.monotone hz.1
    have h₂ := c.ordered.monotone hz.2
    omega
  · rw [keyBetween, min_eq_right hal, max_eq_left hal] at hz
    have h₁ := c.ordered.monotone hz.1
    have h₂ := c.ordered.monotone hz.2
    omega

/-- An intervening column different from the visited vertex either has
height zero or belongs to a different live vertex on the same key interval. -/
theorem ray_cases {past : History n} {t rem : ℕ} {u : BinaryTree (Entry ℤ)}
    (h : c.Agrees past t rem u) {a x z : Fin n} {k : ℤ} {v : Entry ℤ}
    (hk : c.address a / 2 = k) (hx : c.address x = c.core v.key)
    (hfit : Fits k rem) (hvfit : Fits v.key rem)
    (hz : keyBetween a x z) (hne : z ≠ x) :
    colHeightBelow past z t = 0 ∨ ∃ e ∈ u,
      e.key ≠ v.key ∧ min k v.key ≤ e.key ∧ e.key ≤ max k v.key ∧
      colHeightBelow past z t = e.date := by
  by_cases hpos : 0 < colHeightBelow past z t
  · have hr := c.key_range hk hx hz
    have hzfit : Fits (c.address z / 2) rem := by unfold Fits at *; omega
    obtain ⟨e, he, ha⟩ := h.2 z hzfit hpos
    have hekey : c.address z / 2 = e.key := ha ▸ c.core_key e.key
    refine Or.inr ⟨e, he, ?_, by omega, by omega, h.1 z e he ha⟩
    intro heq
    exact hne (c.ordered.injective (ha.trans ((congrArg c.core heq).trans hx.symm)))
  · exact Or.inl (le_antisymm (le_of_not_gt hpos) (colHeightBelow_nonneg _ _ _))

/-- Local weak visibility and strict visibility for a noneligible vertex,
given domination on the endpoint side of its subtree. -/
theorem visible_of_dominates {past : History n} {t rem : ℕ} {u : BinaryTree (Entry ℤ)}
    (h : c.Agrees past t rem u) {a x : Fin n} {k : ℤ} {v : Entry ℤ}
    (hk : c.address a / 2 = k) (hx : c.address x = c.core v.key)
    (hv : v ∈ u) (hne : x ≠ a) (hfit : Fits k rem) (hvfit : Fits v.key rem)
    (dominates : ∀ e ∈ u, e.key ≠ v.key → min k v.key ≤ e.key → e.key ≤ max k v.key →
      Dominates v e) :
    WeakPreviousRecord past a x t ∧
      (0 < colHeightBelow past x t → v.eligible = false → StrictPreviousRecord past a x t) := by
  have height := h.1 x v hv hx
  have bound (z) (hz : keyBetween a x z) (hd : z ≠ x) :
      colHeightBelow past z t ≤ v.date ∧
        (0 < v.date → v.eligible = false → colHeightBelow past z t < v.date) := by
    rcases c.ray_cases h hk hx hfit hvfit hz hd with h0 | ⟨e, he, hne', hlo, hhi, hdate⟩
    · rw [h0]
      exact ⟨by positivity, fun hp _ => by exact_mod_cast hp⟩
    · obtain ⟨hle, hflag⟩ := dominates _ he hne' hlo hhi
      rw [hdate]
      refine ⟨by exact_mod_cast hle, fun hp hf => ?_⟩
      have hlt : e.date < v.date := lt_of_le_of_ne hle (fun eq => by
        have := hflag hp eq
        simp_all)
      exact_mod_cast hlt
  constructor
  · intro z hz
    rcases eq_or_ne z x with rfl | hd
    · rfl
    · rw [height]
      exact (bound _ hz hd).1
  · intro hp hf
    refine ⟨hne, hp, fun z hz hd => ?_⟩
    rw [height] at hp ⊢
    exact (bound _ hz hd).2 (by exact_mod_cast hp) hf

end DateColumns

/-- Recording one operation sets each visited column to the current time and
preserves every other column's date. -/
theorem colHeightBelow_add_visit {past : History n} {t : ℕ} (hb : HistoryBelow past t)
    (marks : Finset (Fin n)) (x : Fin n) :
    colHeightBelow (addRow past marks t) x (t+1 : ℕ) =
      if x ∈ marks then (t : ℤ) else colHeightBelow past x t := by
  split_ifs with hx
  · apply le_antisymm
    · unfold colHeightBelow
      rw [Finset.fold_max_le]
      exact ⟨by positivity, fun d hd => by change d ≤ t; have := (mem_colRowsBelow.mp hd).2; omega⟩
    · exact le_colHeightBelow_of_mem (rowPoint_mem_addRow past hx) (by omega)
  · unfold colHeightBelow
    congr 1
    ext d
    simp only [mem_colRowsBelow, mem_addRow, hx, false_and, or_false]
    constructor
    · exact fun ⟨hp,_⟩ => ⟨hp,hb _ hp⟩
    · exact fun ⟨hp,hd⟩ => ⟨hp,by omega⟩

end DynamicallySuboptimal.Deque
