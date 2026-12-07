import DynamicallySuboptimal.PatternAvoidance.RepresentativeSnapshot
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting representative conflicts by outer row and inner keys

Ordered source slabs and disjoint key chunks within each slab determine the
inner row of a conflict uniquely from its outer row and two exact keys.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

/-- Two inner source slabs with the same target key cannot both conflict
with an earlier outer slab and the same inner key pair. The earlier
receipt raw would lie inside the later conflict's empty rectangle. -/
theorem no_later_conflict_of_same_inner_keys {n : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {pB pF qF : Point n}
    (hpB : accessColAt X pB < pB.1)
    (hpF : S.IsRepresentative pF)
    (hqF : S.IsRepresentative qF)
    (hpFr : accessColAt X pF < pF.1)
    (hBF : pB.1 < pF.1) (hdisj : RightRaysDisjoint X pB pF)
    (hkey : pF.1 = qF.1)
    {lo hi : ℤ} {a e : Fin n}
    (hsource : lo < S.previousDate pF)
    (hsource_order : S.previousDate pF < S.previousDate qF)
    (hsource_end : S.previousDate qF ≤ hi)
    (haB : a ≤ pB.1) (hFe : pF.1 ≤ e)
    (hempty : NoOriginalInSlab X lo hi a e) : False := by
  have hraw := raw_between_of_rightRaysDisjoint hpB hpFr hBF hdisj
  have hqsource : (pF.1, S.previousDate qF) ∈ S.grid := by
    simpa only [hkey] using hqF.source_mem
  have hreceipt := receipt_le_later_contact hqsource hsource_order
  have hrawmem := originalAt_mem_initialGrid hpF.1
  have hafe : a ≤ e := le_trans haB (le_trans (le_of_lt hBF) hFe)
  apply hempty (accessColAt X pF, pF.2) hrawmem
  · exact lt_trans hsource hpF.source_lt_receipt
  · exact hreceipt.trans hsource_end
  · simpa only [keyBetween, min_eq_left hafe, max_eq_right hafe] using
      And.intro (haB.trans hraw.1) ((le_of_lt hraw.2).trans hFe)


/-- Local properties of virtual rows of actual rightward representatives.
The grid/chunk construction must supply these properties. -/
structure RepresentativeRowGeometry {n : ℕ} {B V : Type*} [LinearOrder B]
    {X : List (Fin n)} (S : RepresentativeSnapshot X) (band : V → B)
    (first last : B → ℤ) (keys : V → Finset (Fin n))
    (groups : V → Finset (Point n)) : Prop where
  band_order : ∀ i j, i < j → last i < first j
  representative : ∀ r p, p ∈ groups r → S.IsRepresentative p
  rightward : ∀ r p, p ∈ groups r → accessColAt X p < p.1
  source_bounds : ∀ r p, p ∈ groups r →
    first (band r) ≤ S.previousDate p ∧ S.previousDate p ≤ last (band r)
  after_band : ∀ r p, p ∈ groups r → last (band r) < p.2
  target_in_chunk : ∀ r p, p ∈ groups r → p.1 ∈ keys r
  rays_disjoint : ∀ r p, p ∈ groups r → ∀ q, q ∈ groups r → p ≠ q →
    RightRaysDisjoint X p q
  chunks_disjoint : ∀ r s, band r = band s → r ≠ s → Disjoint (keys r) (keys s)

/-- The identifying data of a conflict. The actual bracketing outer
markers are witnesses of validity and need not be part of its identity. -/
structure RepresentativeConflict (V : Type*) (n : ℕ) where
  outer : V
  inner : V
  low : Fin n
  high : Fin n
  deriving DecidableEq

instance {V : Type*} [Fintype V] (n : ℕ) : Fintype (RepresentativeConflict V n) :=
  Fintype.ofEquiv (V × V × Fin n × Fin n) {
    toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
    invFun := fun p => (p.outer, p.inner, p.low, p.high)
    left_inv := by rintro ⟨_, _, _, _⟩; rfl
    right_inv := by intro p; cases p; rfl }

/-- An outer chunk and inner source slab conflict if the inner pair is
also in the outer chunk and some outer bracket contains no original in
the intervening half-open time slab. -/
structure IsRepresentativeConflict {n : ℕ} {B V : Type*} [LinearOrder B]
    (X : List (Fin n)) (band : V → B) (last : B → ℤ)
    (keys : V → Finset (Fin n)) (groups : V → Finset (Point n))
    (c : RepresentativeConflict V n) : Prop where
  later : band c.outer < band c.inner
  increasing : c.low < c.high
  low_outer : c.low ∈ keys c.outer
  high_outer : c.high ∈ keys c.outer
  low_inner : ∃ p ∈ groups c.inner, p.1 = c.low
  high_inner : ∃ p ∈ groups c.inner, p.1 = c.high
  bracket : ∃ a ∈ keys c.outer, ∃ e ∈ keys c.outer,
    a < c.low ∧ c.high < e ∧
      NoOriginalInSlab X (last (band c.outer)) (last (band c.inner)) a e

/-- Actual valid conflicts for this finite row system. -/
noncomputable def representativeConflicts {n : ℕ} {B V : Type*} [LinearOrder B] [Fintype V]
    (X : List (Fin n)) (band : V → B) (last : B → ℤ)
    (keys : V → Finset (Fin n)) (groups : V → Finset (Point n)) :
    Finset (RepresentativeConflict V n) := by
  classical
  exact Finset.univ.filter (IsRepresentativeConflict X band last keys groups)

private theorem not_two_conflicts_in_increasing_inner_bands {n : ℕ} {B V : Type*} [LinearOrder B]
    {X : List (Fin n)} {S : RepresentativeSnapshot X} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (geometry : RepresentativeRowGeometry S band first last keys groups)
    {c d : RepresentativeConflict V n}
    (hc : IsRepresentativeConflict X band last keys groups c)
    (hd : IsRepresentativeConflict X band last keys groups d)
    (houter : c.outer = d.outer) (hlow : c.low = d.low) (hhigh : c.high = d.high)
    (hbands : band c.inner < band d.inner) : False := by
  obtain ⟨pB, hpB, hpBkey⟩ := hc.low_inner
  obtain ⟨pF, hpF, hpFkey⟩ := hc.high_inner
  obtain ⟨qF, hqF, hqFkey⟩ := hd.high_inner
  obtain ⟨a, _, e, _, halow, hhighe, hempty⟩ := hd.bracket
  have hpBF : pB.1 < pF.1 := by simpa only [hpBkey, hpFkey] using hc.increasing
  have hne : pB ≠ pF := fun heq => (ne_of_lt hpBF) (congrArg Prod.fst heq)
  have hdisj := geometry.rays_disjoint c.inner pB hpB pF hpF hne
  have hsp := geometry.source_bounds c.inner pF hpF
  have hsq := geometry.source_bounds d.inner qF hqF
  apply no_later_conflict_of_same_inner_keys
    (lo := last (band d.outer)) (hi := last (band d.inner)) (a := a) (e := e)
    (geometry.rightward c.inner pB hpB)
    (geometry.representative c.inner pF hpF)
    (geometry.representative d.inner qF hqF)
    (geometry.rightward c.inner pF hpF) hpBF hdisj
    (hpFkey.trans (hhigh.trans hqFkey.symm))
  · have horder := geometry.band_order (band c.outer) (band c.inner) hc.later
    rw [houter] at horder
    exact lt_of_lt_of_le horder hsp.1
  · exact lt_of_le_of_lt hsp.2 (lt_of_lt_of_le
      (geometry.band_order _ _ hbands) hsq.1)
  · exact hsq.2
  · exact le_of_lt (halow.trans_eq (hlow.symm.trans hpBkey.symm))
  · rw [hpFkey, hhigh]
    exact le_of_lt hhighe
  · exact hempty

/-- The actual next-contact and empty-rectangle arguments prove that the
outer row and exact key pair determine the inner virtual row. -/
theorem representativeConflict_inner_unique {n : ℕ} {B V : Type*} [LinearOrder B]
    {X : List (Fin n)} {S : RepresentativeSnapshot X} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (geometry : RepresentativeRowGeometry S band first last keys groups)
    {c d : RepresentativeConflict V n}
    (hc : IsRepresentativeConflict X band last keys groups c)
    (hd : IsRepresentativeConflict X band last keys groups d)
    (houter : c.outer = d.outer) (hlow : c.low = d.low) (hhigh : c.high = d.high) :
    c.inner = d.inner := by
  rcases lt_trichotomy (band c.inner) (band d.inner) with hlt | heq | hgt
  · exact (not_two_conflicts_in_increasing_inner_bands geometry hc hd houter hlow hhigh hlt).elim
  · by_contra hne
    obtain ⟨pF, hpF, hpFkey⟩ := hc.high_inner
    obtain ⟨qF, hqF, hqFkey⟩ := hd.high_inner
    have hcKey : c.high ∈ keys c.inner := hpFkey ▸ geometry.target_in_chunk _ _ hpF
    have hdKey : c.high ∈ keys d.inner :=
      hhigh.symm ▸ (hqFkey ▸ geometry.target_in_chunk _ _ hqF)
    exact Finset.disjoint_left.mp (geometry.chunks_disjoint _ _ heq hne) hcKey hdKey
  · exact (not_two_conflicts_in_increasing_inner_bands geometry hd hc
      houter.symm hlow.symm hhigh.symm hgt).elim

/-- A chunk of at most `k` exact keys contributes at most `k²` conflicts.
This bound is proved from actual next contacts and disjoint rays, rather
than assumed as an injectivity field of the row geometry. -/
theorem card_representativeConflicts_le {n : ℕ} {B V : Type*} [LinearOrder B] [Fintype V]
    {X : List (Fin n)} {S : RepresentativeSnapshot X} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (geometry : RepresentativeRowGeometry S band first last keys groups)
    {k : ℕ} (hkeys : ∀ r, (keys r).card ≤ k) :
    (representativeConflicts X band last keys groups).card ≤ Fintype.card V * (k * k) := by
  classical
  let S := representativeConflicts X band last keys groups
  let f : S → Σ r : V, (keys r) × (keys r) := fun c =>
    ⟨c.val.outer,
      ⟨c.val.low, (Finset.mem_filter.mp c.property).2.low_outer⟩,
      ⟨c.val.high, (Finset.mem_filter.mp c.property).2.high_outer⟩⟩
  have hf : Function.Injective f := by
    intro c d h
    have houter : c.val.outer = d.val.outer := congrArg Sigma.fst h
    have hlow : c.val.low = d.val.low := congrArg (fun x => (x.2.1 : Fin n)) h
    have hhigh : c.val.high = d.val.high := congrArg (fun x => (x.2.2 : Fin n)) h
    have hinner := representativeConflict_inner_unique geometry
      (Finset.mem_filter.mp c.property).2 (Finset.mem_filter.mp d.property).2 houter hlow hhigh
    apply Subtype.ext
    calc
      c.val = ⟨c.val.outer, c.val.inner, c.val.low, c.val.high⟩ := rfl
      _ = ⟨d.val.outer, d.val.inner, d.val.low, d.val.high⟩ := by
        rw [houter, hinner, hlow, hhigh]
      _ = d.val := rfl
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_prod] at hcard
  calc
    S.card ≤ ∑ r : V, (keys r).card * (keys r).card := hcard
    _ ≤ ∑ _r : V, k * k :=
      Finset.sum_le_sum fun r _ => Nat.mul_le_mul (hkeys r) (hkeys r)
    _ = Fintype.card V * (k * k) := by simp

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
