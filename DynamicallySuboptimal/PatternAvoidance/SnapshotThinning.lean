import DynamicallySuboptimal.PatternAvoidance.SnapshotDiscardCounting
import DynamicallySuboptimal.Geometry.FiniteFibreCounting

/-!
# Thinning and long-ray counts for a representative snapshot

A representative is chosen from each occupied child-vertex and parent
target-band pair. Long rays from a fixed child vertex occupy different
target bands because their exact rays are disjoint.
-/

namespace DynamicallySuboptimal.Snapshot.RepresentativeSnapshot

open DynamicallySuboptimal.Geometry

def childVertexParentKey {n : ℕ} {X : List (Fin n)} (S : RepresentativeSnapshot X)
    (D d : ℕ) (p : Point n) : (ℕ × ℕ) × ℕ :=
  (S.sourceVertex D p, uniformKeyBand (D * d) p.1)

/-- Select one member of each occupied child-vertex/parent-target pair. -/
theorem exists_thin_childVertexParentKey {n D d : ℕ} {X : List (Fin n)}
    {S : RepresentativeSnapshot X} (E : Finset (Point n)) :
    ∃ F ⊆ E, F.card = (E.image (S.childVertexParentKey D d)).card ∧
      F.image (S.childVertexParentKey D d) = E.image (S.childVertexParentKey D d) ∧
      (↑F : Set (Point n)).InjOn (S.childVertexParentKey D d) := by
  let label := S.childVertexParentKey D d
  have hsurj : (↑E : Set (Point n)).SurjOn label ↑(E.image label) := by
    intro b hb
    exact Finset.mem_image.mp hb
  obtain ⟨F, hsub, hinj, himg⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn (↑E : Set (Point n)) (E.image label) hsurj
  refine ⟨F, fun p hp => hsub hp, ?_, himg, hinj⟩
  exact (Finset.card_image_of_injOn hinj).symm.trans (congrArg Finset.card himg)

/-- Two long rays at the same child vertex cannot end in the same
parent key band. Their common target band would force the rays to
overlap, for either ray direction. -/
theorem eq_of_long_rays_same_childVertexParentKey {n D d : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {leftward : Bool} {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D leftward E)
    {p q : Point n} (hp : p ∈ E) (hq : q ∈ E)
    (hlongp : uniformKeyBand (D * d) (accessColAt X p) ≠ uniformKeyBand (D * d) p.1)
    (hlongq : uniformKeyBand (D * d) (accessColAt X q) ≠ uniformKeyBand (D * d) q.1)
    (hlabel : S.childVertexParentKey D d p = S.childVertexParentKey D d q) : p = q := by
  by_contra hne
  let band := @uniformKeyBand n (D * d)
  have hmono : Monotone band := uniformKeyBand_monotone _
  have hb : band p.1 = band q.1 := congrArg Prod.snd hlabel
  have hdisj := hE.rays_disjoint p hp q hq hne (congrArg Prod.fst hlabel)
  cases leftward
  · have hpr : band (accessColAt X p) < band p.1 :=
      lt_of_le_of_ne (hmono (hE.rightward hp).le) hlongp
    have hqr : band (accessColAt X q) < band q.1 :=
      lt_of_le_of_ne (hmono (hE.rightward hq).le) hlongq
    change RightRaysDisjoint X p q at hdisj
    rcases hdisj with h | h
    · exact (not_le_of_gt hqr) (hb ▸ hmono h)
    · exact (not_le_of_gt hpr) (hb.symm ▸ hmono h)
  · have hpl : p.1 < accessColAt X p := of_decide_eq_true (hE.side p hp)
    have hql : q.1 < accessColAt X q := of_decide_eq_true (hE.side q hq)
    have hpr : band p.1 < band (accessColAt X p) :=
      lt_of_le_of_ne (hmono hpl.le) hlongp.symm
    have hqr : band q.1 < band (accessColAt X q) :=
      lt_of_le_of_ne (hmono hql.le) hlongq.symm
    change accessColAt X p ≤ q.1 ∨ accessColAt X q ≤ p.1 at hdisj
    rcases hdisj with h | h
    · exact (not_le_of_gt hpr) (hb.symm ▸ hmono h)
    · exact (not_le_of_gt hqr) (hb ▸ hmono h)

/-- The number of long rays is at most the number of occupied
child-vertex/parent-target pairs. -/
theorem card_long_parent_rays_le {n D d : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {leftward : Bool} {E : Finset (Point n)} (hE : S.IsCoarseRepresentativeFamily D leftward E) :
    (E.filter fun p => uniformKeyBand (D * d) (accessColAt X p) ≠
        uniformKeyBand (D * d) p.1).card ≤ (E.image (S.childVertexParentKey D d)).card := by
  apply Finset.card_le_card_of_injOn (S.childVertexParentKey D d)
  · intro p hp
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
  · intro p hp q hq heq
    obtain ⟨hpE, hpl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqE, hql⟩ := Finset.mem_filter.mp hq
    exact eq_of_long_rays_same_childVertexParentKey hE hpE hqE hpl hql heq

/-- Summing the number of child vertices per target band counts exactly
the distinct child-vertex/parent-target pairs. -/
theorem sum_card_child_vertices_in_parent_key_bands {n D d : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    (E : Finset (Point n)) :
    (∑ K ∈ E.image (fun p => uniformKeyBand (D * d) p.1),
      ((representativesInKeyBand (D * d) E K).image
        (S.sourceVertex D)).card) =
      (E.image (S.childVertexParentKey D d)).card := by
  unfold representativesInKeyBand
  rw [sum_card_image_fibres_eq_card_pair_image E
    (fun p => uniformKeyBand (D * d) p.1) (S.sourceVertex D)]
  rw [← Finset.card_image_of_injective _ (@Prod.swap_injective ℕ (ℕ × ℕ))]
  rw [Finset.image_image]
  rfl

/-- A subfamily's sum of child vertex counts over the original family's
parent key bands is bounded by the original pair count. -/
theorem sum_card_child_vertices_in_parent_key_bands_le {n D d : ℕ} {X : List (Fin n)} {S : RepresentativeSnapshot X}
    {E F : Finset (Point n)} (hF : F ⊆ E) :
    (∑ K ∈ E.image (fun p => uniformKeyBand (D * d) p.1),
      ((representativesInKeyBand (D * d) F K).image
        (S.sourceVertex D)).card) ≤
      (E.image (S.childVertexParentKey D d)).card := by
  rw [← sum_card_child_vertices_in_parent_key_bands E]
  exact Finset.sum_le_sum fun K _ =>
    Finset.card_le_card (Finset.image_subset_image
      (Finset.filter_subset_filter _ hF))

end DynamicallySuboptimal.Snapshot.RepresentativeSnapshot
