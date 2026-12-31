-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LayerFraction
public import NearCube.LayerCompare
public import NearCube.CapMain

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {p : ℝ}

/-- The cap includes all the r-subsets whose weight is at most the layer
mean. Counting by exchanges gives a uniform absolute constant. -/
theorem cap_baseline (hn : 0 < n) (hr : (r:ℝ) < n*p) (hs : 2*r ≤ n) :
    n.choose r * r ≤ 24 * n * capCount n p := by
  obtain ⟨w,_,hw,he⟩ := weight_count_attained hn p
  let O : Sample n := Finset.univ
  let u : Fin n → ℝ := fun i => w i - (n:ℝ)⁻¹
  have hu : sampleSum u O = 0 := by
    have hn' : (n:ℝ) ≠ 0 := by positivity
    simp [sampleSum,u,O,Finset.sum_sub_distrib,hw,hn']
  have hc : O.card = n := Finset.card_fin _
  have ht := layer_fraction hu (by rwa [hc]) (s := r) (by rwa [hc])
  rw [Finset.card_powersetCard,hc] at ht
  rw [← he]
  apply ht.trans
  refine Nat.mul_le_mul_left _ (Finset.card_le_card ?_)
  intro A hA
  obtain ⟨ha,hv⟩ := Finset.mem_filter.mp hA
  have ha' := (Finset.mem_powersetCard.mp ha).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  simp only [sampleSum,u,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,ha',
    sub_nonpos,← div_eq_mul_inv] at hv
  apply hv.trans_lt
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact hr

theorem cap_radius (hn : 0 < n) (hp : capRange p) :
    ((capRadius n p):ℝ) < n*p ∧ n*p ≤ (capRadius n p:ℝ) + 1 ∧
      100 * capRadius n p ≤ 15 * n := by
  have h0 := mul_pos (show (0:ℝ) < n by positivity) hp.1
  have hc : 0 < ⌈(n:ℝ)*p⌉₊ := by rw [Nat.lt_ceil,Nat.cast_zero]; exact h0
  have hr : (capRadius n p:ℝ) < n*p := by rw [← Nat.lt_ceil]; unfold capRadius; omega
  refine ⟨hr,?_,?_⟩
  · have he : capRadius n p + 1 = ⌈(n:ℝ)*p⌉₊ := by unfold capRadius; omega
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,he]
    exact Nat.le_ceil _
  · have he : p ≤ 0.15 := by linarith [(cap_interval hp).2.1]
    have ht : 100*(capRadius n p:ℝ) ≤ 15 * n := by
      linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ) by positivity)]
    exact_mod_cast ht

theorem cap_order (hn : 0 < n) (hp : capRange p) :
    p * hammingVolume n (capRadius n p) ≤ 96 * capCount n p ∧
      capCount n p ≤ hammingVolume n (capRadius n p) := by
  refine ⟨?_,cap_count_uniform_upper hn hp.1⟩
  obtain ⟨hr,hl,hu⟩ := cap_radius hn hp
  let r := capRadius n p
  by_cases h0 : capRadius n p = 0
  · rw [h0] at hl ⊢
    rw [cap_count_small hn hp.1 (by simpa using hl)]
    simp [hammingVolume]
    linarith [(cap_interval hp).2.1]
  have hm : (1:ℝ) ≤ capRadius n p := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hv : (hammingVolume n r:ℝ) ≤ 2 * n.choose r := by
    exact_mod_cast (layer_compare n r hu).2.1
  have hb : (n.choose r:ℝ) * r ≤ 24 * n * (capCount n p:ℝ) := by
    exact_mod_cast cap_baseline hn hr (by omega)
  have h1 : n*p ≤ 2*(r:ℝ) := by unfold r; linarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  change (n:ℝ) * (p * hammingVolume n r) ≤ _
  linarith only [hb,mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (hammingVolume n r)),
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg r)]

end NearCube
