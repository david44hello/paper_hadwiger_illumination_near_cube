-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem stirling_bounds {n : ℕ} (hn : 0 < n) :
    (2:ℝ)*Real.sqrt n*(n/Real.exp 1)^n ≤ n.factorial ∧
    (n.factorial:ℝ) ≤ 4*Real.sqrt n*(n/Real.exp 1)^n := by
  constructor
  · apply le_trans _ (Stirling.le_factorial_stirling n)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Real.sqrt_mul (by positivity)]
    have h : 2 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_three]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have he : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    cases n with
    | zero => omega
    | succ n => exact Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  rw [Stirling.stirlingSeq_one,Stirling.stirlingSeq,div_le_iff₀ (by positivity)] at he
  apply he.trans
  rw [Real.sqrt_mul (by positivity),← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  gcongr
  linarith [Real.exp_one_lt_three]

end NearCube
