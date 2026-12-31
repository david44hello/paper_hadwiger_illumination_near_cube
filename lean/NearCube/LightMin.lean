-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CapClasses
public import NearCube.CapZero
public import NearCube.SlabData
public import NearCube.WeightClip
public import NearCube.WeightGrow
public import NearCube.WeightLayer

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {p : ℝ}

theorem light_minimum (hn : 10^10 ≤ n) (hp : capRange p) :
    ∃ w : Coords n, lightWeights w ∧ weightCount w p ≤ capCount n p := by
  obtain ⟨w,hw,hs,he⟩ := weight_count_attained (show 0 < n by omega) p
  by_cases hu : p ≤ 1/4000
  · obtain ⟨v,hv,hv1,hv2,hv3⟩ := weight_clip (by omega) hu w hw hs
    refine ⟨v,⟨hv,hv1,hv2⟩,?_⟩
    rw [← he]
    refine Finset.card_le_card fun A hA => Finset.mem_filter.mpr ?_
    exact ⟨Finset.mem_univ _,hv3 A (Finset.mem_filter.mp hA).2⟩
  refine ⟨w,⟨hw,hs,fun i => ?_⟩,he.le⟩
  by_contra! hi
  let r := ⌈(n:ℝ)*p⌉₊ - 1
  have hr : (r:ℝ) < n*p := by
    rw [← Nat.lt_ceil]
    have hc : 0 < ⌈(n:ℝ)*p⌉₊ := by
      rw [Nat.lt_ceil,Nat.cast_zero]
      exact mul_pos (by exact_mod_cast (show 0 < n by omega)) hp.1
    unfold r; omega
  have hp' : p ≤ 0.15 := by linarith [(cap_interval hp).2.1]
  have hs' : 100*r ≤ 15*n := by
    have he : 100*(r:ℝ) ≤ 15*n := by
      linarith [mul_le_mul_of_nonneg_left hp' (show 0 ≤ (n:ℝ) by positivity)]
    exact_mod_cast he
  have h1 : (n-1).choose (r+10) ≤ 8000 * weightCount w p :=
    weight_layer hn (not_le.mp hu) hp' w hw hs i hi r hr
  rw [he] at h1
  exact (weight_grow hn r hs').not_ge (h1.trans (Nat.mul_le_mul_left _
    (cap_count_uniform_upper (by omega) hp.1)))

end NearCube
