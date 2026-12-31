-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LayerAsymptotic

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

/-- Two explicit uniform comparisons. The first pair compares each minimum
with the Hamming volume, the second compares that volume with the entropy
expression. The constants are positive for every fixed p in the stated range. -/
theorem cap_fixed {p : ℝ} (hp : capRange p) : ∀ᶠ n : ℕ in atTop,
    let V := (hammingVolume n (capRadius n p) : ℝ)
    let estimate := fun C : Set (Set (Euc n)) =>
      (p/768)*V ≤ leastDeficit C ∧ (leastDeficit C:ℝ) ≤ 8*V
    estimate (symmetricLevel n p) ∧ estimate (distanceLevel n p) ∧
    estimate (concentricLevel n p) ∧
    (p/16)*entropyOrder n p ≤ V ∧ V ≤ (4/p)*entropyOrder n p := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*p) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp.1
  filter_upwards [caps,eventually_gt_atTop (0:ℕ),ht.eventually (eventually_gt_atTop 1)]
    with n hc hn hn'
  obtain ⟨hr,hu,hl⟩ := cap_radius hn hp
  have hk : 1 ≤ capRadius n p := by
    by_contra! h
    have hz : capRadius n p = 0 := by omega
    rw [hz,Nat.cast_zero,zero_add] at hu
    exact hu.not_gt hn'
  obtain ⟨he,hf⟩ := layer_asymptotic hp hn hk hr hu hl
  obtain ⟨h1,h2,h3⟩ := hc p hp
  obtain ⟨hb,ht'⟩ := cap_order hn hp
  intro V estimate
  have h (C : Set (Set (Euc n))) (hC : capConclusion C p) : estimate C := by
    have hd : (capCount n p:ℝ) ≤ 8*leastDeficit C := by exact_mod_cast hC.2.2.1
    have hm : (leastDeficit C:ℝ) ≤ 8*(capCount n p:ℝ) := by exact_mod_cast hC.2.2.2
    have ht'' : (capCount n p:ℝ) ≤ V := by unfold V; exact_mod_cast ht'
    change (p/768)*V ≤ (leastDeficit C:ℝ) ∧ (leastDeficit C:ℝ) ≤ 8*V
    change p * V ≤ 96 * (capCount n p:ℝ) at hb
    constructor <;> linarith
  refine ⟨h _ h1,h _ h2,h _ h3,by unfold V; linarith,?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hp.1]
  unfold V; linarith

end NearCube
