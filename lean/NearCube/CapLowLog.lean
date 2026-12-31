-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Sampling

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r s k j : ℕ} {p : ℝ}

theorem cap_low_log {d q : ℝ} (hp : 0 < p) (hd : 0 < d) (hd' : d ≤ 1)
    (hq : 0 < q) (hq' : q ≤ 1) (hj : 1 ≤ j)
    (hb : (d/256)^j ≤ (j:ℝ)*q*p) (hc : (j:ℝ) * d ≤ 131072*q) :
    d * ((1-Real.log p) / (1-Real.log d)) ≤ 2000000 * q := by
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hu : Real.log d ≤ 0 := by linarith [Real.log_le_sub_one_of_pos hd]
  have hq0 : Real.log q ≤ 0 := by linarith [Real.log_le_sub_one_of_pos hq]
  have h2 : Real.log 256 ≤ 8 := by
    rw [show (256:ℝ) = 2^8 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h3 := Real.log_le_log (by positivity) hb
  rw [Real.log_pow,Real.log_div hd.ne' (by norm_num),Real.log_mul (by positivity) hp.ne',
    Real.log_mul (by positivity) hq.ne'] at h3
  have h4 : 1-Real.log p ≤ 11*j*(1-Real.log d) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < j),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) j),
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j) hu]
  have h5 : (1-Real.log p)/(1-Real.log d) ≤ 11*j :=
    (div_le_iff₀ (by linarith)).mpr h4
  linarith only [mul_le_mul_of_nonneg_left h5 hd.le,hc,hq]

end NearCube
