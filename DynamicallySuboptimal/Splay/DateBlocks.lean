import DynamicallySuboptimal.Splay.SplayInvariant

/-! Zig-zags on a path with last-visit dates. On one positive date a turn consumes one
of the two possible changes from after-tree root to arm to leaf. -/

namespace DynamicallySuboptimal.Traversal.Splay

variable {α : Type*}

def Role.level : Role → ℕ
  | .root => 2
  | .leaf => 0
  | _ => 1

theorem Role.level_le_two (r : Role) : r.level ≤ 2 := by cases r <;> decide

private theorem turn_on_same_date {c p g : Role} {a b : Bool}
    (hp : Role.edge p a c) (hg : Role.edge g b p) :
    (a != b).toNat + c.level ≤ g.level := by
  cases p <;> cases a <;> cases b <;> cases g <;> cases c <;>
    simp_all [Role.edge, Role.next, Role.level]

/-- The parents that start a new date above their path child, together with zero-date parents. -/
def boundaries (child : Entry α) : List (Frame (Entry α)) → List (Entry α)
  | [] => []
  | f :: fs =>
    if child.date < f.entry.date ∨ f.entry.date = 0 then
      f.entry :: boundaries f.entry fs
    else boundaries f.entry fs

private theorem head_child {c : Entry α} {l r : BinaryTree (Entry α)} {f : Frame (Entry α)}
    (h : Valid (f.fill (.node c l r))) :
    c.date ≤ f.entry.date ∧
      (0 < f.entry.date → c.date = f.entry.date → Role.edge f.entry.role f.dir c.role) := by
  rcases f with ⟨d,p,o⟩
  cases d
  · exact h.2.2.2
  · exact h.2.2.1

def EdgeChain (c : Entry α) : List (Frame (Entry α)) → Prop
  | [] => True
  | f :: fs =>
    (c.date ≤ f.entry.date ∧
      (0 < f.entry.date → c.date = f.entry.date → Role.edge f.entry.role f.dir c.role)) ∧
    EdgeChain f.entry fs

theorem chain_of_valid {c : Entry α} {l r : BinaryTree (Entry α)} {fs : List (Frame (Entry α))}
    (h : Valid (plug (.node c l r) fs)) : EdgeChain c fs := by
  induction fs generalizing c l r with
  | nil => trivial
  | cons f fs ih =>
    obtain ⟨hv, _⟩ := plug_descendants Valid (fun h => h.1) (fun h => h.2.1)
      (f.fill (.node c l r)) fs h
    refine ⟨head_child hv, ?_⟩
    rcases f with ⟨d,p,o⟩
    cases d <;> apply ih h

/-- A boundary pays for at most three turns, including the reset of the role level. -/
theorem zigzags_le_boundaries (c : Entry α) (fs : List (Frame (Entry α)))
    (h : EdgeChain c fs) : zigzags fs + c.role.level ≤ 2 + 3 * (boundaries c fs).length := by
  induction fs using zigzags.induct generalizing c with
  | case1 p g fs ih =>
    obtain ⟨⟨hcp,ep⟩, ⟨hpg,eg⟩, tail⟩ := h
    have hrec := ih g.entry tail
    have hc := c.role.level_le_two
    have ht : (p.dir != g.dir).toNat ≤ 1 := by cases p.dir <;> cases g.dir <;> decide
    simp only [zigzags, boundaries]
    split_ifs with a b b
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · have step := turn_on_same_date (ep (by omega) (by omega)) (eg (by omega) (by omega))
      omega
  | case2 fs hshort =>
    cases fs with
    | nil => simpa [zigzags, boundaries] using c.role.level_le_two
    | cons f fs =>
      cases fs with
      | nil =>
        simp only [zigzags, Nat.zero_add]
        have := c.role.level_le_two
        omega
      | cons g fs => exact (hshort f g fs rfl).elim

end DynamicallySuboptimal.Traversal.Splay
