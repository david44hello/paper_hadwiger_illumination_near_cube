-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {a b c R C : ℝ}

theorem log_grows : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log m :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)

theorem power_absorb (hm : 1 ≤ m) (hl : 1 ≤ Real.log m) (hr : 1 ≤ R) :
    R^m ≤ (m:ℝ)^3 * Real.log m * R^m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh := one_le_pow₀ (n := 3) hm'
  exact le_mul_of_one_le_left (zero_le_one.trans (one_le_pow₀ hr))
    (one_le_mul_of_one_le_of_one_le hh hl)

theorem exp_absorb (hc : 0 < c) (hC : 0 < C) : ∀ᶠ m : ℕ in atTop,
    C * (m:ℝ)^3 * Real.log m * (2 * Real.exp (-c))^m ≤
      (2:ℝ)^m * Real.exp (-(c/2) * m) := by
  have hbase : 1 < Real.exp (c/2) := Real.one_lt_exp_iff.mpr (by positivity)
  have hlim : Tendsto (fun m : ℕ => (m:ℝ)^4 / Real.exp (c/2)^m) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt _ hbase
  have hs := hlim.eventually_lt_const (inv_pos.mpr hC)
  filter_upwards [hs, eventually_gt_atTop (0 : ℕ)] with m h hm
  have hp : 0 < (m:ℝ) := by positivity
  rw [inv_eq_one_div,div_lt_div_iff₀ (by positivity) hC,one_mul] at h
  have hu : C * (m:ℝ)^3 * Real.log m ≤ Real.exp (c/2)^m := by
    have ht : Real.log m ≤ (m:ℝ) := by linarith [Real.log_le_sub_one_of_pos hp]
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C * (m:ℝ)^3)).trans
      (by linarith)
  apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (2*Real.exp (-c))^m)).trans
  rw [← mul_pow,mul_left_comm,← Real.exp_add,mul_pow,← Real.exp_natCast_mul,
    show (m:ℝ)*(c/2 + -c) = -(c/2)*m by ring]

end NearCube
