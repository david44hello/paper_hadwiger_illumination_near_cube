-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CapUpperOrder

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem cap_uniform_count {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : capRange p) :
    (capRadius n p = 0 → capCount n p = 1) ∧
    capEstimate n p ≤ 2 * 10^8 * (capCount n p:ℝ) ∧
    (capCount n p:ℝ) ≤ 10^8 * capEstimate n p := by
  obtain ⟨hr,hu,hs⟩ := cap_radius hn hp
  by_cases hz : capRadius n p = 0
  · have he : capCount n p = 1 := cap_count_small hn hp.1 (by simpa [hz] using hu)
    norm_num [capEstimate,hz,he]
  let r := capRadius n p
  have h1 : 1 ≤ r := Nat.pos_of_ne_zero hz
  have h : CapLayer n r p (n*p-r) (r/(n:ℝ)) :=
    ⟨h1,hs,hp.1,sub_pos.mpr hr,sub_le_iff_le_add'.mpr hu,by positivity,
      div_mul_cancel₀ _ (by positivity),by ring⟩
  have ht : capEstimate n p = capScale r p (n*p-r) * hammingVolume n r := by
    simp only [capEstimate,r,if_neg hz]
  rw [ht]
  exact ⟨fun h0 => (hz h0).elim,cap_lower_order h,cap_upper_order h hp rfl⟩

/-- Theorem 10.1, with absolute comparison factors. The dimension
threshold is independent of p and covers all three minimum deficits. -/
theorem cap_formula : ∀ᶠ n : ℕ in atTop, ∀ p, capRange p →
    (capRadius n p = 0 → capCount n p = 1) ∧
    capEstimate n p ≤ 2 * 10^8 * (capCount n p:ℝ) ∧
    (capCount n p:ℝ) ≤ 10^8 * capEstimate n p ∧
    capComparison n p (symmetricLevel n p) ∧
    capComparison n p (distanceLevel n p) ∧
    capComparison n p (concentricLevel n p) := by
  filter_upwards [caps,eventually_gt_atTop (0:ℕ)] with n hc hn
  intro p hp
  obtain ⟨h0,h1,h2⟩ := cap_uniform_count hn hp
  obtain ⟨hs,hd,ht⟩ := hc p hp
  have he (C : Set (Set (Euc n))) (h : capConclusion C p) : capComparison n p C := by
    have hl : (capCount n p:ℝ) ≤ 8*leastDeficit C := by exact_mod_cast h.2.2.1
    have hu : (leastDeficit C:ℝ) ≤ 8*capCount n p := by exact_mod_cast h.2.2.2
    exact ⟨h.1,h.2.1,by linarith only [hl,h1],by linarith only [hu,h2]⟩
  exact ⟨h0,h1,h2,he _ hs,he _ hd,he _ ht⟩

end NearCube
