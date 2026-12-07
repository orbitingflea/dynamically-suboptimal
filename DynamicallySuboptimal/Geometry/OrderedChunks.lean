import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Contiguous chunks of an ordered finite set

The rank of a key is its number of predecessors in the set. Dividing
that rank by a positive chunk size partitions the set into contiguous
chunks of at most that size. A subset of marked keys uses at most
`1 + |W| / k` chunks of the full touched-key set `W`.
-/

namespace DynamicallySuboptimal.Geometry

def orderedRank {α : Type*} [LinearOrder α] (W : Finset α) (x : α) : ℕ :=
  (W.filter (· < x)).card

theorem orderedRank_mono {α : Type*} [LinearOrder α] (W : Finset α) :
    Monotone (orderedRank W) := by
  intro x y hxy
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzW, hzx⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hzW, lt_of_lt_of_le hzx hxy⟩

theorem orderedRank_strict_of_mem {α : Type*} [LinearOrder α] {W : Finset α}
    {x y : α} (hx : x ∈ W) (hxy : x < y) : orderedRank W x < orderedRank W y := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨hzW, hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzW, lt_trans hzx hxy⟩
  · intro heq
    have hxright : x ∈ W.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    have hxleft : x ∈ W.filter (· < x) := heq ▸ hxright
    exact lt_irrefl x (Finset.mem_filter.mp hxleft).2

theorem orderedRank_lt_card {α : Type*} [LinearOrder α] {W : Finset α}
    {x : α} (hx : x ∈ W) : orderedRank W x < W.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hxleft : x ∈ W.filter (· < x) := by rw [heq]; exact hx
  exact lt_irrefl x (Finset.mem_filter.mp hxleft).2

theorem orderedRank_injOn {α : Type*} [LinearOrder α] (W : Finset α) :
    Set.InjOn (orderedRank W) W := by
  intro x hx y hy heq
  rcases lt_trichotomy x y with hxy | heqxy | hyx
  · exact ((ne_of_lt (orderedRank_strict_of_mem hx hxy)) heq).elim
  · exact heqxy
  · exact ((ne_of_lt (orderedRank_strict_of_mem hy hyx)) heq.symm).elim

/-- Equal predecessor counts mean that the intervening half-open
interval contains no member of the finite set. -/
theorem orderedRank_eq_iff_no_mem_Ico {α : Type*} [LinearOrder α]
    (W : Finset α) {x y : α} (hxy : x ≤ y) :
    orderedRank W x = orderedRank W y ↔
      ∀ z ∈ W, x ≤ z → z < y → False := by
  have hsub : W.filter (· < x) ⊆ W.filter (· < y) := by
    intro z hz
    obtain ⟨hzW, hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzW, lt_of_lt_of_le hzx hxy⟩
  constructor
  · intro hcard z hzW hxz hzy
    have heq : W.filter (· < x) = W.filter (· < y) :=
      Finset.eq_of_subset_of_card_le hsub (by exact hcard.ge)
    have hzright : z ∈ W.filter (· < y) := Finset.mem_filter.mpr ⟨hzW, hzy⟩
    have hzleft : z ∈ W.filter (· < x) := heq ▸ hzright
    exact (not_lt_of_ge hxz) (Finset.mem_filter.mp hzleft).2
  · intro hno
    apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hzW, hzx⟩
      exact ⟨hzW, lt_of_lt_of_le hzx hxy⟩
    · rintro ⟨hzW, hzy⟩
      refine ⟨hzW, ?_⟩
      by_contra hnot
      exact hno z hzW (le_of_not_gt hnot) hzy

def orderedChunkIndex {α : Type*} [LinearOrder α] (W : Finset α) (k : ℕ) (x : α) : ℕ :=
  orderedRank W x / k

def orderedChunk {α : Type*} [LinearOrder α] (W : Finset α) (k i : ℕ) : Finset α :=
  W.filter fun x => orderedChunkIndex W k x = i

@[simp] theorem mem_orderedChunk {α : Type*} [LinearOrder α]
    {W : Finset α} {k i : ℕ} {x : α} :
    x ∈ orderedChunk W k i ↔ x ∈ W ∧ orderedChunkIndex W k x = i := by
  simp [orderedChunk]

theorem orderedChunkIndex_mono {α : Type*} [LinearOrder α] (W : Finset α) (k : ℕ) :
    Monotone (orderedChunkIndex W k) := by
  intro x y hxy
  exact Nat.div_le_div_right (orderedRank_mono W hxy)

theorem mem_orderedChunk_self {α : Type*} [LinearOrder α] {W : Finset α}
    (k : ℕ) {x : α} (hx : x ∈ W) : x ∈ orderedChunk W k (orderedChunkIndex W k x) := by
  exact mem_orderedChunk.mpr ⟨hx, rfl⟩

/-- Chunks are contiguous in the original exact-key order. -/
theorem mem_orderedChunk_of_between {α : Type*} [LinearOrder α] {W : Finset α}
    {k i : ℕ} {x y z : α} (hx : x ∈ orderedChunk W k i)
    (hz : z ∈ orderedChunk W k i) (hyW : y ∈ W) (hxy : x ≤ y) (hyz : y ≤ z) :
    y ∈ orderedChunk W k i := by
  obtain ⟨_, hxid⟩ := mem_orderedChunk.mp hx
  obtain ⟨_, hzid⟩ := mem_orderedChunk.mp hz
  have hlow := orderedChunkIndex_mono W k hxy
  have hhigh := orderedChunkIndex_mono W k hyz
  exact mem_orderedChunk.mpr ⟨hyW, by omega⟩

/-- Different chunks have disjoint ordered key spans. -/
theorem orderedChunk_lt_of_index_lt {α : Type*} [LinearOrder α] {W : Finset α}
    {k i j : ℕ} {x y : α} (hx : x ∈ orderedChunk W k i)
    (hy : y ∈ orderedChunk W k j) (hij : i < j) : x < y := by
  obtain ⟨_, hxid⟩ := mem_orderedChunk.mp hx
  obtain ⟨_, hyid⟩ := mem_orderedChunk.mp hy
  by_contra hnot
  have := orderedChunkIndex_mono W k (le_of_not_gt hnot)
  omega

theorem card_orderedChunk_le {α : Type*} [LinearOrder α] (W : Finset α)
    {k : ℕ} (hk : 0 < k) (i : ℕ) : (orderedChunk W k i).card ≤ k := by
  classical
  have hsub : (orderedChunk W k i).image (orderedRank W) ⊆ Finset.Ico (i * k) ((i + 1) * k) := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨_, hid⟩ := mem_orderedChunk.mp hx
    change orderedRank W x / k = i at hid
    have hlo := Nat.div_mul_le_self (orderedRank W x) k
    have hhi := Nat.lt_mul_div_succ (orderedRank W x) hk
    rw [hid] at hlo hhi
    exact Finset.mem_Ico.mpr ⟨hlo, by simpa only [Nat.mul_comm] using hhi⟩
  have hinj : Set.InjOn (orderedRank W) (orderedChunk W k i) := by
    intro x hx y hy hxy
    exact orderedRank_injOn W (mem_orderedChunk.mp hx).1 (mem_orderedChunk.mp hy).1 hxy
  calc
    (orderedChunk W k i).card = ((orderedChunk W k i).image (orderedRank W)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico (i * k) ((i + 1) * k)).card := Finset.card_le_card hsub
    _ = k := by simp only [Nat.card_Ico, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

/-- Markers from any subset of `W` use at most `1 + |W|/k` virtual rows.
The touched-key chunks themselves may contain unmarked keys. -/
theorem card_image_orderedChunkIndex_le {α : Type*} [LinearOrder α]
    (W : Finset α) (k : ℕ) {M : Finset α} (hMW : M ⊆ W) :
    (M.image (orderedChunkIndex W k)).card ≤ 1 + W.card / k := by
  classical
  have hsub : M.image (orderedChunkIndex W k) ⊆ Finset.range (W.card / k + 1) := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_range.mpr
    have hle : orderedRank W x / k ≤ W.card / k :=
      Nat.div_le_div_right (orderedRank_lt_card (hMW hx)).le
    change orderedRank W x / k < W.card / k + 1
    omega
  have hcard := Finset.card_le_card hsub
  simpa only [Finset.card_range, Nat.add_comm] using hcard

/-- Across a finite collection of pieces, virtual marker rows cost at
most one per piece plus total touched keys divided by the chunk size. -/
theorem sum_card_image_orderedChunkIndex_le {α ι : Type*} [LinearOrder α]
    (V : Finset ι) (W M : ι → Finset α) {k : ℕ} (hk : 0 < k)
    (hMW : ∀ v ∈ V, M v ⊆ W v) :
    (∑ v ∈ V, ((M v).image (orderedChunkIndex (W v) k)).card) ≤
      V.card + (∑ v ∈ V, (W v).card) / k := by
  have hquot : (∑ v ∈ V, (W v).card / k) ≤ (∑ v ∈ V, (W v).card) / k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ => Nat.div_mul_le_self _ _
  calc
    _ ≤ ∑ v ∈ V, (1 + (W v).card / k) :=
      Finset.sum_le_sum fun v hv => card_image_orderedChunkIndex_le (W v) k (hMW v hv)
    _ = V.card + ∑ v ∈ V, (W v).card / k := by rw [Finset.sum_add_distrib]; simp
    _ ≤ _ := Nat.add_le_add_left hquot _

end DynamicallySuboptimal.Geometry
