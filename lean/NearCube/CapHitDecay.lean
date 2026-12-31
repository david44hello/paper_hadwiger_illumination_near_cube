-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Sampling

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r s k j : ℕ} {p : ℝ}

theorem cap_hit_decay {d t : ℝ} (hp : 0 < p) (hd : p ≤ d) (hs : d ≤ 1/10^8)
    (ht : 1 ≤ t) (he : t * (1 - Real.log d) = 1 - Real.log p)
    (hj : 1 ≤ j) (hm : 100 * j * t ≤ (s:ℝ)) :
    (16*d)^s * (2:ℝ)^j ≤ p^j * (p/2)^j := by
  have hd' := hp.trans_le hd
  have h1 : Real.log d ≤ -10 := by
    have h3 : (1:ℝ) ≤ Real.log 3 := by
      simpa using Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
    have hh := Real.log_le_log hd' (hs.trans (show (1:ℝ)/10^8 ≤ 1/3^10 by norm_num))
    rw [Real.log_div (by norm_num) (by positivity),Real.log_one,Real.log_pow] at hh
    norm_num at hh
    linarith
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h3 : Real.log 16 ≤ 4 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
    linarith
  have h4 : Real.log (16*d) ≤ -(1-Real.log d)/2 := by
    rw [Real.log_mul (by norm_num) hd'.ne']
    linarith
  have h5 : Real.log p ≤ -10 := (Real.log_le_log hp hd).trans h1
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,Real.log_div hp.ne' (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) s),
    mul_le_mul_of_nonneg_right hm (show 0 ≤ 1 - Real.log d by linarith),
    mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) j),
    congrArg (fun x : ℝ => j*x) he, Nat.cast_nonneg (α := ℝ) j]

end NearCube
