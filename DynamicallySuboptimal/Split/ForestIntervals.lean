import DynamicallySuboptimal.Split.Greedy
import DynamicallySuboptimal.Split.ForestPreorder

/-! Ordered intervals, local clocks, and separator routing for split forests.
Visibility compares dates only within the current interval. -/

namespace DynamicallySuboptimal.Split

open Deque
open Greedy (active)

variable {n : ℕ} {σ : Type*}

def Interval (B : Finset (Fin n)) := ∀ a ∈ B, ∀ y ∈ B, ∀ z,
  keyBetween a y z → z ∈ B

theorem Interval.left {B : Finset (Fin n)} (h : Interval B) (p : Fin n) :
    Interval (B.filter (· < p)) := by
  intro a ha y hy z hz
  obtain ⟨ha,la⟩ := Finset.mem_filter.mp ha
  obtain ⟨hy,ly⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨h _ ha _ hy _ hz,hz.2.trans_lt (max_lt la ly)⟩

theorem Interval.right {B : Finset (Fin n)} (h : Interval B) (p : Fin n) :
    Interval (B.filter (p < ·)) := by
  intro a ha y hy z hz
  obtain ⟨ha,la⟩ := Finset.mem_filter.mp ha
  obtain ⟨hy,ly⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨h _ ha _ hy _ hz,(lt_min la ly).trans_le hz.1⟩

structure SameDates (B : Finset (Fin n)) (l g : HeightState n) : Prop where
  absent : ∀ x ∈ B, l x = ⊥ ↔ g x = ⊥
  order : ∀ x ∈ B, ∀ y ∈ B, l x < l y ↔ g x < g y

theorem SameDates.restrict {B D : Finset (Fin n)} {l g : HeightState n}
    (h : SameDates B l g) (sub : D ⊆ B) : SameDates D l g :=
  ⟨fun _ hx => h.absent _ (sub hx),fun _ hx _ hy => h.order _ (sub hx) _ (sub hy)⟩

theorem SameDates.record {B : Finset (Fin n)} {l g : HeightState n}
    (h : SameDates B l g) (closed : Interval B) {a x : Fin n} (ha : a ∈ B) (hx : x ∈ B) :
    recordVisible l a x ↔ recordVisible g a x := by
  unfold recordVisible
  refine and_congr Iff.rfl (and_congr (h.absent x hx).not ?_)
  constructor <;> intro each z hz hn
  · exact (h.order z (closed a ha x hx z hz) x hx).mp (each _ hz hn)
  · exact (h.order z (closed a ha x hx z hz) x hx).mpr (each _ hz hn)

theorem SameDates.update {B : Finset (Fin n)} {l g : HeightState n} {u t : ℕ}
    (h : SameDates B l g) (hl : FreshAt l u) (hg : FreshAt g t) (m : Finset (Fin n)) :
    SameDates B (updateHeights l m u) (updateHeights g m t) := by
  constructor
  · intro x hx
    by_cases hm : x ∈ m
    · simp [updateHeights,hm,rowHeight]
    · simpa [updateHeights,hm] using h.absent x hx
  · intro x hx y hy
    by_cases hmx : x ∈ m <;> by_cases hmy : y ∈ m <;>
      simp [updateHeights,hmx,hmy,(hl x),(hg x),not_lt_of_ge (hl y).le,not_lt_of_ge (hg y).le,
        h.order x hx y hy]

def pivots : Forest (Fin n) σ → Finset (Fin n)
  | .component _ => ∅
  | .cut p l r => insert p (pivots l ∪ pivots r)

def candidates (B : Finset (Fin n)) (f : Forest (Fin n) σ) (a : Fin n) :=
  B ∩ active (pivots f) a

theorem candidates_left {B : Finset (Fin n)} {p a : Fin n} {l r : Forest (Fin n) σ}
    (hr : ∀ z ∈ pivots r, p < z) (hap : a < p) :
    candidates B (.cut p l r) a = candidates (B.filter (· < p)) l a := by
  ext y
  simp only [candidates,pivots,active,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_union]
  unfold keyBetween
  constructor
  · rintro ⟨hy,no⟩
    have ny := no p (Or.inl rfl)
    refine ⟨⟨hy,?_⟩,fun z hz => no z (Or.inr (Or.inl hz))⟩
    grind
  · rintro ⟨⟨hy,hyp⟩,no⟩
    refine ⟨hy,?_⟩
    rintro z (rfl | hl | hz)
    · grind
    · exact no _ hl
    · have := hr _ hz
      grind

theorem candidates_right {B : Finset (Fin n)} {p a : Fin n} {l r : Forest (Fin n) σ}
    (hl : ∀ z ∈ pivots l, z < p) (hpa : p < a) :
    candidates B (.cut p l r) a = candidates (B.filter (p < ·)) r a := by
  ext y
  simp only [candidates,pivots,active,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_union]
  unfold keyBetween
  constructor
  · rintro ⟨hy,no⟩
    have ny := no p (Or.inl rfl)
    refine ⟨⟨hy,?_⟩,fun z hz => no z (Or.inr (Or.inr hz))⟩
    grind
  · rintro ⟨⟨hy,hpy⟩,no⟩
    refine ⟨hy,?_⟩
    rintro z (rfl | hz | hr)
    · grind
    · have := hl _ hz
      grind
    · exact no _ hr

theorem candidates_pivot (B : Finset (Fin n)) (p : Fin n) (l r : Forest (Fin n) σ) :
    candidates B (.cut p l r) p = ∅ := by
  ext y
  simp [candidates,active,pivots,keyBetween]

end DynamicallySuboptimal.Split
