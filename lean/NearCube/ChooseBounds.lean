-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CapIncluded
public import NearCube.StirlingBounds

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n j : ℕ}

theorem choose_root_lower (h : j ≤ n) : (n:ℝ)^j ≤ (j:ℝ)^j * n.choose j := by
  simpa using cap_included (le_refl j) h

theorem choose_root_upper (h : j ≤ n) : (j:ℝ)^j * n.choose j ≤ (4*(n:ℝ))^j := by
  by_cases hj : j = 0
  · simp [hj]
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hj
  have h2 : 1 ≤ Real.sqrt j := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    simpa using h1
  have h3 : ((j:ℝ)/4)^j ≤ j.factorial := by
    apply le_trans _ (stirling_bounds (Nat.pos_of_ne_zero hj)).1
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 2*Real.sqrt j))
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg j) (Real.exp_pos _)
      (by linarith [Real.exp_one_lt_three])
  have h4 : (n.choose j:ℝ)*j.factorial ≤ (n:ℝ)^j :=
    (le_div_iff₀ (by positivity)).mp (Nat.choose_le_pow_div _ _)
  rw [mul_pow]
  have hh := (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (n.choose j))).trans h4
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
  linarith only [hh]

end NearCube
