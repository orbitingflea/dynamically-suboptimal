import DynamicallySuboptimal.Geometry.History

/-!
# Touched Keys in a Time Slab

Helper predicate counting exact keys touched in a time slab within a chosen
spatial region.
-/

namespace DynamicallySuboptimal.Snapshot

/-- Exact keys touched in a time slab and belonging to a chosen spatial
region. This uses all points of the fine grid, not only group markers. -/
def touchedKeysInSlab {n : ℕ} (G : History n) (lo hi : ℤ)
    (region : Finset (Fin n)) : Finset (Fin n) :=
  ((G.filter fun p => lo ≤ p.2 ∧ p.2 ≤ hi).image Prod.fst) ∩ region

theorem mem_touchedKeysInSlab {n : ℕ} {G : History n} {lo hi : ℤ}
    {region : Finset (Fin n)} {x : Fin n} :
    x ∈ touchedKeysInSlab G lo hi region ↔
      x ∈ region ∧ ∃ v, lo ≤ v ∧ v ≤ hi ∧ (x, v) ∈ G := by
  classical
  simp only [touchedKeysInSlab, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
    Prod.exists]
  constructor
  · rintro ⟨⟨y, v, ⟨hy, hlo, hhi⟩, rfl⟩, hx⟩
    exact ⟨hx, v, hlo, hhi, hy⟩
  · rintro ⟨hx, v, hlo, hhi, hv⟩
    exact ⟨⟨x, v, ⟨hv, hlo, hhi⟩, rfl⟩, hx⟩

end DynamicallySuboptimal.Snapshot
