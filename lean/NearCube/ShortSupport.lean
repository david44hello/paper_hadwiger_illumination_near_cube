-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortRoot

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open Real
variable {u v w z p q x : ℝ}

private theorem log_support (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) :
    u * (log v - log u + log p) ≤ p*v - u := by
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (mul_pos hp hv) hu)) hu.le
  rw [log_div (mul_pos hp hv).ne' hu.ne',log_mul hp.ne' hv.ne', mul_sub u (p*v/u),
    mul_div_cancel₀ _ hu.ne'] at hh
  linarith

theorem joint_support (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q)
    (hs : p+q = 1) : jointEntropy u v ≤ -(u * log p + v * log q) := by
  unfold jointEntropy
  linarith only [log_support hu (add_pos hu hv) hp, log_support hv (add_pos hu hv) hq,
    congrArg (fun a => a*(u+v)) hs]

theorem joint_tangent (hu : 0 < u) (hv : 0 < v) :
    jointEntropy u v = -(u * log (u/(u+v)) + v * log (v/(u+v))) := by
  rw [jointEntropy,log_div hu.ne' (add_pos hu hv).ne',log_div hv.ne' (add_pos hu hv).ne']
  ring

theorem joint_segment (hu : 1/2 < u) (hv : 1/2 < v) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (1-x)*jointEntropy u v + x*jointEntropy (u-1/2) (v-1/2) ≤
      jointEntropy (u-x/2) (v-x/2) := by
  have ha : 0 < u-x/2 := by linarith
  have hb : 0 < v-x/2 := by linarith
  have hp := div_pos ha (add_pos ha hb)
  have hq := div_pos hb (add_pos ha hb)
  have hs : (u-x/2)/(u-x/2+(v-x/2)) + (v-x/2)/(u-x/2+(v-x/2)) = 1 := by
    rw [← add_div,div_self (add_pos ha hb).ne']
  rw [joint_tangent ha hb]
  linarith only [mul_le_mul_of_nonneg_left
    (joint_support (by linarith : 0 < u) (by linarith : 0 < v) hp hq hs) (sub_nonneg.mpr hx'),
    mul_le_mul_of_nonneg_left (joint_support (sub_pos.mpr hu) (sub_pos.mpr hv) hp hq hs) hx]

end NearCube
