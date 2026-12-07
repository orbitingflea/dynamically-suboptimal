import DynamicallySuboptimal.Deque.TraceCounting

/-! Sum a potential inequality on actual search rows. A paying mark is a request,
a first visit, or a strict representative. -/

namespace DynamicallySuboptimal.Traversal.Splay

open Snapshot DynamicallySuboptimal.Geometry Deque

variable {n : ℕ}

/-- The `charged` field holds marks that pay for turns and visits on this row. -/
def RowFacts (G : History n) (t : ℕ) (r : MarkedRow n) : Prop :=
  (∀ x ∈ r.marks, x ≠ r.request → WeakPreviousRecord G r.request x t) ∧
  (∀ x ∈ r.charged, x ∈ r.marks ∧
    (x = r.request ∨ colHeightBelow G x t = 0 ∨ StrictPreviousRecord G r.request x t))

def SearchCertificate (past : History n) (t credit : ℕ) : List (MarkedRow n) → Prop
  | [] => True
  | r :: rs => RowFacts past t r ∧ ∃ available,
      r.marks.card + 2 * available ≤ 2 * credit + 32 * (1 + r.charged.card) ∧
      SearchCertificate (addRow past r.marks t) (t + 1) available rs

private theorem row_facts {past : History n} {t credit : ℕ} {rows : List (MarkedRow n)}
    (h : SearchCertificate past t credit rows) (k : ℕ) (hk : k < rows.length) :
    RowFacts (MarkedRow.history past t rows) (t + k) rows[k] := by
  induction rows generalizing past t credit k with
  | nil => simp at hk
  | cons r rs ih =>
    obtain ⟨head, av, _, tail⟩ := h
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero, RowFacts, WeakPreviousRecord,
        StrictPreviousRecord, MarkedRow.height_before]
      exact head
    | succ k =>
      have hrec :=  ih tail k (by simpa using hk)
      simpa only [MarkedRow.history, List.map_cons, historyFromTrace, List.getElem_cons_succ,
        Nat.add_right_comm t 1 k, Nat.add_assoc] using hrec

private def snapshot (rows : List (MarkedRow n)) (h : SearchCertificate ∅ 1 0 rows) :
    RepresentativeSnapshot (rows.map MarkedRow.request) where
  grid := MarkedRow.history ∅ 1 rows
  row_bounds := by
    intro p hp
    obtain hp | ⟨k,hk,_,ht⟩ := (mem_historyFromTrace _ _ _ _).mp hp
    · exact (Finset.notMem_empty _ hp).elim
    simp only [List.length_map] at hk ⊢
    omega
  weak_visibility := by
    intro p hp hn
    obtain hp | ⟨k,hk,hx,ht⟩ := (mem_historyFromTrace _ _ _ _).mp hp
    · exact (Finset.notMem_empty _ hp).elim
    simp only [List.length_map, List.getElem_map] at hk hx
    have ht' : p.2 = ((k + 1 : ℕ) : ℤ) := by omega
    have ha := accessColAt_eq_getElem (rows.map MarkedRow.request) (by simpa using hk) ht'
    rw [List.getElem_map] at ha
    rw [ha] at hn ⊢
    rw [ht]
    exact (row_facts h k hk).1 _ hx hn

private theorem amortized {past : History n} {t credit : ℕ} {rows : List (MarkedRow n)}
    (h : SearchCertificate past t credit rows) :
    (rows.map (fun r => r.marks.card)).sum ≤
      2 * credit + 32 * (rows.length + (rows.map (fun r => r.charged.card)).sum) := by
  induction rows generalizing past t credit with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨_, av, step, tail⟩ := h
    have := ih tail
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem first_marks_le {X : List (Fin n)} (S : RepresentativeSnapshot X) :
    (S.grid.filter fun p => S.previousDate p = 0).card ≤ n := by
  let A := S.grid.filter fun p => S.previousDate p = 0
  have excl (p q : Point n) (hp : p ∈ A) (hq : q ∈ A) (heq : p.1 = q.1)
      (hlt : p.2 < q.2) : False := by
    have hpg := (Finset.mem_filter.mp hp).1
    have hp' : (q.1, p.2) ∈ S.grid := by simpa only [← heq] using hpg
    have lo := (S.row_bounds p hpg).1
    have le : p.2 ≤ S.previousDate q := le_colHeightBelow_of_mem hp' hlt
    have hz := (Finset.mem_filter.mp hq).2
    omega
  have hinj : Set.InjOn Prod.fst (A : Set (Point n)) := by
    intro p hp q hq heq
    rcases lt_trichotomy p.2 q.2 with lt | eq | gt
    · exact (excl p q hp hq heq lt).elim
    · exact Prod.ext heq eq
    · exact (excl q p hq hp heq.symm gt).elim
  exact (Finset.card_image_of_injOn hinj).ge.trans (by simpa using Finset.card_le_univ (A.image Prod.fst))

private theorem payers_le (rows : List (MarkedRow n)) (h : SearchCertificate ∅ 1 0 rows) :
    (rows.map (fun r => r.charged.card)).sum ≤ rows.length + n + (snapshot rows h).representatives.card := by
  classical
  let S := snapshot rows h
  let X := rows.map MarkedRow.request
  let F := S.grid.filter fun p => S.previousDate p = 0
  let P := historyFromTrace (∅ : History n) 1 (rows.map MarkedRow.charged)
  have sub : P ⊆ initialGrid X ∪ F ∪ S.representatives := by
    intro p hp
    obtain hp | ⟨k,hk,hx,ht⟩ := (mem_historyFromTrace _ _ _ _).mp hp
    · exact (Finset.notMem_empty _ hp).elim
    simp only [List.length_map, List.getElem_map] at hk hx
    obtain ⟨hm, pay⟩ := (row_facts h k hk).2 _ hx
    have hg : p ∈ S.grid := by
      apply (mem_historyFromTrace _ _ _ _).mpr
      exact Or.inr ⟨k, by simpa using hk, by simpa using hm, ht⟩
    have ht' : p.2 = ((k + 1 : ℕ) : ℤ) := by omega
    have ha := accessColAt_eq_getElem X (by simpa [X] using hk) ht'
    simp only [X, List.getElem_map] at ha
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hi : p ∈ initialGrid X
    · exact Or.inl (Or.inl hi)
    obtain eq | hz | hs := pay
    · exact Or.inl (Or.inl (mem_initialGrid_iff.mpr
        ⟨k, by simpa [X] using hk, Prod.ext (by simpa [X] using eq) ht'⟩))
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hg, by
        change colHeightBelow (MarkedRow.history ∅ 1 rows) p.1 p.2 = 0
        rwa [ht]⟩))
    · exact Or.inr (RepresentativeSnapshot.mem_representatives.mpr ⟨hg, hi, by
        rw [ha, ht]; exact hs⟩)
  have e := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have e' := Finset.card_union_le (initialGrid X) F
  have hf : F.card ≤ n := first_marks_le S
  simp only [P, card_historyFromTrace_empty, List.map_map, Function.comp_def] at e
  rw [card_initialGrid] at e'
  have hl : X.length = rows.length := List.length_map _
  rw [hl] at e'
  change _ ≤ rows.length + n + S.representatives.card
  omega

/-- Search certificates count one request per row, at most one first visit per key,
and the strict records. This accounting allows repeated requests. -/
theorem exists_snapshot_of_certificate (rows : List (MarkedRow n))
    (cert : SearchCertificate ∅ 1 0 rows) :
    ∃ S : RepresentativeSnapshot (rows.map MarkedRow.request),
      S.grid.card = (rows.map (fun r => r.marks.card)).sum ∧
      S.grid.card ≤ 32 * (2 * rows.length + n + S.representatives.card) := by
  let S := snapshot rows cert
  have hcard : S.grid.card = (rows.map (fun r => r.marks.card)).sum := by
    simp only [S, snapshot, MarkedRow.history, card_historyFromTrace_empty, List.map_map,
      Function.comp_def]
  have ha := amortized cert
  have hp := payers_le rows cert
  change _ ≤ rows.length + n + S.representatives.card at hp
  exact ⟨S, hcard, by omega⟩

/-- A single constant works for all certified searches whose requests avoid any pattern of length `s`. -/
theorem exists_search_cost_bound (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) {n : ℕ} (rows : List (MarkedRow n)),
      SearchCertificate ∅ 1 0 rows →
      IsStrictPermutation (rows.map MarkedRow.request) →
      AvoidsPermutation π (initialGrid (rows.map MarkedRow.request)) →
      (rows.map (fun r => r.marks.card)).sum ≤ C * rows.length := by
  obtain ⟨C, hC⟩ :=
    RepresentativeSnapshot.exists_card_snapshot_le_mul_length_of_mul_profile_budget_of_length_eq
      s 128 (by decide)
  refine ⟨C, fun π {n} rows cert perm avoid => ?_⟩
  obtain ⟨S, hcard, hbudget⟩ := exists_snapshot_of_certificate rows cert
  have hlen := perm.2
  simp only [List.length_map] at hlen
  have hn : S.grid.card ≤ 96 * rows.length + 32 * S.representatives.card := by omega
  have hr : (S.grid.card : ℝ) ≤ 96 * rows.length + 32 * S.representatives.card := by exact_mod_cast hn
  have bound := hC π _ _ S perm.2 avoid (by
    have hu := S.card_representatives_le_length_add_twoDirectionProfile_one
    simp only [List.length_map] at hu ⊢
    have hf := S.twoDirectionProfile_nonneg 1
    norm_num at *
    linarith)
  simpa only [hcard, List.length_map] using bound

end DynamicallySuboptimal.Traversal.Splay
