import DynamicallySuboptimal.PatternAvoidance.SnapshotCoarseProfile

/-!
# Initial representative families

At unit width, a representative with a nonoriginal source occupies an
empty source cell. The source's exact time and key band determine the
next contact. Strict visibility separates rays with a common source time.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot


/-- The exact positive source of every representative in this family is
a nonoriginal point of the snapshot. -/
noncomputable def nonoriginalSourceRepresentatives {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) : Finset (Point n) := by
  classical
  exact S.representatives.filter fun p => colPred S.grid p ∉ initialGrid X

private theorem source_eq_of_unit_vertex_eq {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {p q : Point n}
    (hp : S.IsRepresentative p) (hq : S.IsRepresentative q)
    (hv : S.sourceVertex 1 p = S.sourceVertex 1 q) :
    S.previousDate p = S.previousDate q :=
  uniformTimeBand_one_inj hp.2.2.2.1 hq.2.2.2.1 (congrArg Prod.fst hv)

private theorem site_eq_of_unit_vertex_and_key_band_eq {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {p q : Point n}
    (hp : S.IsRepresentative p) (hq : S.IsRepresentative q)
    (hv : S.sourceVertex 1 p = S.sourceVertex 1 q)
    (hk : uniformKeyBand 1 p.1 = uniformKeyBand 1 q.1) : p = q := by
  have hcol : p.1 = q.1 := Fin.ext (by simpa only [uniformKeyBand, Nat.div_one] using hk)
  have hpos (r : Point n) (hr : r ∈ S.grid) : 0 < r.2 :=
    lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (S.row_bounds r hr).1
  exact colPred_injOn S.grid ⟨hp.1, hpos p hp.1⟩ ⟨hq.1, hpos q hq.1⟩
    (Prod.ext hcol (source_eq_of_unit_vertex_eq hp hq hv))

private theorem left_ray_separated {n : ℕ} {G : History n} {raw x y : Fin n}
    {s t : ℤ} (hxy : x < y) (hsource : (y, s) ∈ G) (hst : s < t)
    (hxdate : colHeightBelow G x t = s) (hxrecord : StrictPreviousRecord G raw x t) :
    raw < y := by
  by_contra h
  have hyr : y ≤ raw := le_of_not_gt h
  have hxr : x < raw := lt_of_lt_of_le hxy hyr
  have hkey : keyBetween raw x y := by
    simpa only [keyBetween, min_eq_right hxr.le, max_eq_left hxr.le] using
      And.intro hxy.le hyr
  have hlt := hxrecord.2.2 y hkey (ne_of_gt hxy)
  have hle := le_colHeightBelow_of_mem hsource hst
  omega

private theorem unit_rays_disjoint {n : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} {p q : Point n}
    (hp : S.IsRepresentative p) (hq : S.IsRepresentative q) (hpq : p ≠ q)
    (hv : S.sourceVertex 1 p = S.sourceVertex 1 q)
    (leftward : Bool) : RepresentativeRaysDisjoint X leftward p q := by
  have hsource := source_eq_of_unit_vertex_eq hp hq hv
  have hcolne : p.1 ≠ q.1 := by
    intro hcol
    exact hpq (site_eq_of_unit_vertex_and_key_band_eq hp hq hv
      (congrArg (uniformKeyBand 1) hcol))
  have hpSource : (p.1, S.previousDate q) ∈ S.grid := hsource ▸ hp.source_mem
  have hqSource : (q.1, S.previousDate p) ∈ S.grid := hsource.symm ▸ hq.source_mem
  cases leftward
  · change RightRaysDisjoint X p q
    rcases lt_or_gt_of_ne hcolne with hpqcol | hqpcol
    · exact Or.inl (right_representatives_separated hpqcol hpSource
        hq.source_lt_receipt rfl hq.2.2).le
    · exact Or.inr (right_representatives_separated hqpcol hqSource
        hp.source_lt_receipt rfl hp.2.2).le
  · change accessColAt X p ≤ q.1 ∨ accessColAt X q ≤ p.1
    rcases lt_or_gt_of_ne hcolne with hpqcol | hqpcol
    · exact Or.inl (left_ray_separated hpqcol hqSource hp.source_lt_receipt rfl hp.2.2).le
    · exact Or.inr (left_ray_separated hqpcol hpSource hq.source_lt_receipt rfl hq.2.2).le

/-- Representatives with nonoriginal sources, on one side of the raw
request at each receipt. -/
noncomputable def initialCoarseFamily {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) (leftward : Bool) : Finset (Point n) :=
  S.nonoriginalSourceRepresentatives.filter fun p => representativeSide X p = leftward

theorem initialCoarseFamily_admissible {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) (leftward : Bool) :
    S.IsCoarseRepresentativeFamily 1 leftward (S.initialCoarseFamily leftward) := by
  classical
  have hsite : ∀ p ∈ S.initialCoarseFamily leftward, S.IsRepresentative p := by
    intro p hp
    exact mem_representatives.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p hp hocc
    have hrep := hsite p hp
    have hnot := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hocc
    have hcol : q.1 = p.1 := Fin.ext
      (by simpa only [uniformKeyBand, Nat.div_one] using congrArg Prod.fst heq)
    have hqpos : 0 < q.2 := pos_row_of_mem_initialGrid hq
    have hrow : q.2 = S.previousDate p :=
      uniformTimeBand_one_inj hqpos hrep.2.2.2.1 (congrArg Prod.snd heq)
    have hqp : q = colPred S.grid p := Prod.ext hcol hrow
    exact hnot (hqp ▸ hq)
  · intro p hp
    have hrep := hsite p hp
    have hspos : 0 < S.previousDate p := hrep.2.2.2.1
    have hlt := hrep.source_lt_receipt
    simp only [sourceBand, uniformTimeBand, Nat.div_one]
    omega
  · intro p hp q hq hpq hv
    exact unit_rays_disjoint (hsite p hp) (hsite q hq) hpq hv leftward
  · intro p hp q hq hv hk
    exact site_eq_of_unit_vertex_and_key_band_eq (hsite p hp) (hsite q hq) hv hk

private theorem card_initialCoarseFamilies {n : ℕ} {X : List (Fin n)}
    (S : RepresentativeSnapshot X) :
    (S.initialCoarseFamily true).card + (S.initialCoarseFamily false).card =
      S.nonoriginalSourceRepresentatives.card := by
  classical
  have hfalse : S.initialCoarseFamily false =
      S.nonoriginalSourceRepresentatives.filter (fun p => ¬ representativeSide X p = true) := by
    ext p
    cases hside : representativeSide X p <;> simp [initialCoarseFamily, hside]
  rw [hfalse]
  exact Finset.card_filter_add_card_filter_not _

/-- The two width-one admissible families contain all representatives
whose source is a nonoriginal. -/
theorem card_nonoriginalSourceRepresentatives_le_twoDirectionProfile_one
    {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) :
    (S.nonoriginalSourceRepresentatives.card : ℝ) ≤ S.twoDirectionProfile 1 := by
  have hleft := card_family_le_rightwardProfile
    (S.initialCoarseFamily_admissible true).reflect_unit_leftward
  rw [card_reflectHistory] at hleft
  have hright := card_family_le_rightwardProfile (S.initialCoarseFamily_admissible false)
  rw [← card_initialCoarseFamilies S, Nat.cast_add, twoDirectionProfile]
  linarith

/-- Each original can be the exact source of at most one representative. -/
theorem card_representatives_le_length_add_nonoriginalSourceRepresentatives
    {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) :
    S.representatives.card ≤ X.length + S.nonoriginalSourceRepresentatives.card := by
  classical
  let O := S.representatives.filter fun p => colPred S.grid p ∈ initialGrid X
  have hO : O.card ≤ (initialGrid X).card := by
    apply Finset.card_le_card_of_injOn (colPred S.grid)
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp q hq heq
      have hp' := mem_representatives.mp (Finset.mem_filter.mp hp).1
      have hq' := mem_representatives.mp (Finset.mem_filter.mp hq).1
      apply colPred_injOn S.grid ⟨hp'.1, ?_⟩ ⟨hq'.1, ?_⟩ heq
      · have := (S.row_bounds p hp'.1).1
        omega
      · have := (S.row_bounds q hq'.1).1
        omega
  have hsplit : O.card + S.nonoriginalSourceRepresentatives.card = S.representatives.card :=
    Finset.card_filter_add_card_filter_not _
  rw [card_initialGrid] at hO
  omega

/-- The count of all representatives is bounded by the sum of the
original-source loss and the width-one profile. -/
theorem card_representatives_le_length_add_twoDirectionProfile_one
    {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X) :
    (S.representatives.card : ℝ) ≤ (X.length : ℝ) + S.twoDirectionProfile 1 := by
  have h : (S.representatives.card : ℝ) ≤
      (X.length : ℝ) + (S.nonoriginalSourceRepresentatives.card : ℝ) := by
    exact_mod_cast S.card_representatives_le_length_add_nonoriginalSourceRepresentatives
  exact h.trans (add_le_add le_rfl S.card_nonoriginalSourceRepresentatives_le_twoDirectionProfile_one)

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
