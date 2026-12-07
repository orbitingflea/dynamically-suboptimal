import DynamicallySuboptimal.Split.ForestIntervals

/-! Independent split components can use their own increasing clocks. The order
of last touches inside each component is the same as under the chronological clock. -/

namespace DynamicallySuboptimal.Split.Greedy

open Deque

variable {n : ℕ}

structure Component (n : ℕ) where
  keys : Finset (Fin n)
  heights : HeightState n
  next : ℕ

def initial (h : HeightState n) : Component n := ⟨Finset.univ,h,1⟩

def operate (c : Component n) (a : Fin n) : Component n × Component n × ℕ :=
  let marks := touchSet c.heights a ∩ c.keys
  let heights := updateHeights c.heights marks c.next
  (⟨c.keys.filter (· < a),heights,c.next+1⟩, ⟨c.keys.filter (a < ·),heights,c.next+1⟩,
    marks.card)

private theorem sameDates_marks {B : Finset (Fin n)} {l g : HeightState n}
    (h : SameDates B l g) (closed : Interval B) {a : Fin n} (ha : a ∈ B) :
    touchSet l a ∩ B = touchSet g a ∩ B := by
  ext x
  simp only [Finset.mem_inter,mem_touchSet]
  apply and_congr_left
  intro hx
  exact or_congr_right (h.record closed ha hx)

private abbrev F (n : ℕ) := Forest (Fin n) (Component n)

private def Good (h : HeightState n) (B : Finset (Fin n)) : F n → Prop
  | .component c => c.keys = B ∧ FreshAt c.heights c.next ∧ SameDates B c.heights h
  | .cut p l r => p ∈ B ∧ Good h (B.filter (· < p)) l ∧ Good h (B.filter (p < ·)) r

private theorem Good.pivots_subset {h : HeightState n} {B : Finset (Fin n)} {f : F n}
    (ok : Good h B f) : pivots f ⊆ B := by
  induction f generalizing B with
  | component => simp [pivots]
  | cut p l r ihl ihr =>
    obtain ⟨hp,hl,hr⟩ := ok
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_filter.mp (ihl hl h)).1
      · exact (Finset.mem_filter.mp (ihr hr h)).1

private theorem Good.congr {h g : HeightState n} {B : Finset (Fin n)} {f : F n}
    (ok : Good h B f) (eq : ∀ x ∈ B, h x = g x) : Good g B f := by
  induction f generalizing B with
  | component c =>
    refine ⟨ok.1,ok.2.1,⟨fun x hx => ?_,fun x hx y hy => ?_⟩⟩
    · exact eq x hx ▸ ok.2.2.absent x hx
    · simpa only [← eq x hx, ← eq y hy] using ok.2.2.order x hx y hy
  | cut p l r il ir =>
    exact ⟨ok.1,il ok.2.1 (fun x hx => eq x (Finset.mem_filter.mp hx).1),
      ir ok.2.2 (fun x hx => eq x (Finset.mem_filter.mp hx).1)⟩

private theorem step_correct (f : F n) (B : Finset (Fin n)) (h : HeightState n) (t : ℕ)
    (a : Fin n) (ha : a ∈ B) (ok : Good h B f) (iv : Interval B) (fresh : FreshAt h t) :
    let m := touchSet h a ∩ candidates B f a
    let result := Forest.step operate f a
    result.2 = m.card ∧ pivots result.1 = insert a (pivots f) ∧
      Good (updateHeights h m t) B result.1 := by
  induction f generalizing B with
  | component c =>
    have ⟨keys,localFresh,agree⟩ := ok
    have eq := sameDates_marks agree iv ha
    have active0 : active (∅ : Finset (Fin n)) a = Finset.univ := by simp [active]
    simp only [Forest.step,operate,pivots,candidates,active0,Finset.inter_univ,keys,eq,Finset.empty_union,Good]
    let m := touchSet h a ∩ B
    have new := agree.update localFresh fresh m
    exact ⟨trivial,trivial,ha,⟨trivial,updateHeights_freshAt_succ m localFresh,new.restrict (Finset.filter_subset _ _)⟩,
      ⟨trivial,updateHeights_freshAt_succ m localFresh,new.restrict (Finset.filter_subset _ _)⟩⟩
  | cut p l r il ir =>
    obtain ⟨hp,hl,hr⟩ := ok
    rcases lt_trichotomy a p with alt | rfl | palt
    · have eq := candidates_left (B := B) (l := l) (fun z hz => (Finset.mem_filter.mp (hr.pivots_subset hz)).2) alt
      simp only [Forest.step,alt,↓reduceIte,eq]
      obtain ⟨costEq, cutEq, subOk⟩ := il _ (Finset.mem_filter.mpr ⟨ha,alt⟩) hl (iv.left p)
      refine ⟨costEq,?_,hp,subOk,hr.congr ?_⟩
      · simp only [pivots,cutEq,Finset.insert_union,Finset.insert_comm]
      · intro z hz
        have hn : z ∉ touchSet h a ∩ candidates (B.filter (· < p)) l a := fun hm =>
          (not_lt_of_gt (Finset.mem_filter.mp hz).2)
            (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hm).2).1).2
        simp [updateHeights,hn]
    · simp only [Forest.step,lt_irrefl,↓reduceIte,candidates_pivot,Finset.inter_empty,
        Finset.card_empty,pivots,Finset.insert_idem]
      refine ⟨trivial, trivial, ?_⟩
      have heq : updateHeights h ∅ t = h := by funext x; simp [updateHeights]
      rw [heq]
      exact ⟨hp, hl, hr⟩
    · have eq := candidates_right (B := B) (r := r) (fun z hz => (Finset.mem_filter.mp (hl.pivots_subset hz)).2) palt
      simp only [Forest.step,(not_lt_of_gt palt),palt,↓reduceIte,eq]
      obtain ⟨costEq, cutEq, subOk⟩ := ir _ (Finset.mem_filter.mpr ⟨ha,palt⟩) hr (iv.right p)
      refine ⟨costEq,?_,hp,hl.congr ?_,subOk⟩
      · simp only [pivots,cutEq,Finset.union_insert,Finset.insert_comm]
      · intro z hz
        have hn : z ∉ touchSet h a ∩ candidates (B.filter (p < ·)) r a := fun hm =>
          (not_lt_of_gt (Finset.mem_filter.mp hz).2)
            (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hm).2).1).2
        simp [updateHeights,hn]

private theorem run_correct (xs : List (Fin n)) (f : F n) (h : HeightState n) (t : ℕ)
    (fresh : FreshAt h t) (ok : Good h Finset.univ f) :
    (Forest.run operate f xs).2 = ((rows h (pivots f) t xs).map (fun r => r.marks.card)).sum := by
  induction xs generalizing f h t with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨he, cuts, new⟩ := step_correct f Finset.univ h t a (Finset.mem_univ _) ok (by simp [Interval]) fresh
    simp only [candidates,Finset.univ_inter] at he new
    rw [Forest.run, rows]
    simp only [List.map_cons,List.sum_cons,he]
    congr 1
    rw [← cuts]
    exact ih _ _ _ (updateHeights_freshAt_succ _ fresh) new

/-- Chronological empty-rectangle touches and the independent split forest have equal
total cost. The equality applies to all schedules; revisiting a removed pivot costs zero. -/
theorem forest_cost_eq (h : HeightState n) (fresh : FreshAt h 1) (xs : List (Fin n)) :
    (Forest.run operate (.component (initial h)) xs).2 = cost h xs := by
  apply run_correct xs _ h 1 fresh
  exact ⟨rfl,fresh,⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩

/-- Any chronological split schedule costs at most a full preorder schedule on the
same key universe, using the same prescribed initial heights. -/
theorem exists_full_preorder_cost_ge (h : HeightState n) (fresh : FreshAt h 1)
    (xs : List (Fin n)) : ∃ U : BST.BSTree n,
      cost h xs ≤ cost h (Snapshot.treePreorder U.tree) := by
  obtain ⟨U,bound⟩ := Forest.exists_full_preorder_cost_ge operate (initial h) xs
  exact ⟨U, by simpa only [forest_cost_eq h fresh] using bound⟩

end DynamicallySuboptimal.Split.Greedy
