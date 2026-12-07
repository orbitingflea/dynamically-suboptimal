import DynamicallySuboptimal.Splay.DateBlocks
import DynamicallySuboptimal.Splay.SplayAccounting
import DynamicallySuboptimal.Deque.TraceCounting

/-! Pay for one search using first visits, strict records and the number of eligible flags. -/

namespace DynamicallySuboptimal.Traversal.Splay

open Deque

variable {n : ℕ}

def markedSearchRow (s : Spine (Entry (Fin n))) : MarkedRow n where
  request := s.focus.key
  marks := (s.path.map Entry.key).toFinset
  charged := ((boundaries s.focus s.frames).map Entry.key).toFinset ∪
    ((s.path.filter (fun e => !e.eligible)).map Entry.key).toFinset

theorem boundaries_sublist {α : Type*} (c : Entry α) (fs : List (Frame (Entry α))) :
    (boundaries c fs).Sublist (fs.map Frame.entry) := by
  induction fs generalizing c with
  | nil => exact .slnil
  | cons f fs ih =>
    simp only [boundaries, List.map_cons]
    split
    · exact (ih f.entry).cons_cons _
    · exact (ih f.entry).cons _

theorem boundaries_path {α : Type*} (s : Spine (Entry α)) :
    (boundaries s.focus s.frames).Sublist s.path :=
  (boundaries_sublist s.focus s.frames).cons _

private theorem ineligible_length {α : Type*} (p : List (Entry α)) :
    (p.filter (fun e => !e.eligible)).length + pathFlags p = p.length := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    cases he : e.eligible <;> simp_all [pathFlags] <;> omega

theorem search_step_balance (s : Spine (Entry (Fin n))) (now : ℕ) (hv : Valid s.before)
    (hn : (s.path.map Entry.key).Nodup) :
    (markedSearchRow s).marks.card + 2 * potential (s.stampedAfter now) ≤
      2 * potential s.before + 32 * (1 + (markedSearchRow s).charged.card) := by
  have hb := (boundaries_path s).map Entry.key
  have hi := (List.filter_sublist (p := fun e : Entry (Fin n) => !e.eligible) (l := s.path)).map Entry.key
  have lb := List.toFinset_card_of_nodup (hn.sublist hb)
  have li := List.toFinset_card_of_nodup (hn.sublist hi)
  simp only [List.length_map] at lb li
  have en := ineligible_length s.path
  have bc : (boundaries s.focus s.frames).length ≤ (markedSearchRow s).charged.card :=
    lb ▸ Finset.card_le_card (Finset.subset_union_left (s₂ := _))
  have ic : (s.path.filter (fun e => !e.eligible)).length ≤ (markedSearchRow s).charged.card :=
    li ▸ Finset.card_le_card (Finset.subset_union_right (s₁ := _))
  have z := zigzags_le_boundaries _ _ (chain_of_valid hv)
  change s.zigzags + _ ≤ _ at z
  have balance := s.potential_balance now
  have marks : (markedSearchRow s).marks.card = s.path.length :=
    (List.toFinset_card_of_nodup hn).trans (List.length_map _)
  omega

end DynamicallySuboptimal.Traversal.Splay
