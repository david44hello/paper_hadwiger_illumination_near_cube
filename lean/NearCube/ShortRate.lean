-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open Real

variable {u v p x r : ℝ}

theorem threshold_continuous : Continuous shortThreshold := by
  unfold shortThreshold jointEntropy
  fun_prop

theorem entropy_derivative (c v r : ℝ) (hr : 0 < r-c) (hv : 0 < v) :
    HasDerivAt (fun x => jointEntropy (x-c) v) (log (r-c+v) - log (r-c)) r := by
  have h1 : HasDerivAt (fun x => x-c) 1 r := (hasDerivAt_id' r).sub_const _
  have h2 := h1.add_const v
  have h3 := (Real.hasDerivAt_mul_log (add_pos hr hv).ne').comp r h2
  have h4 := (Real.hasDerivAt_mul_log hr.ne').comp r h1
  simpa only [Function.comp_def,mul_one,add_sub_add_right_eq_sub,jointEntropy,Pi.sub_apply] using!
    (h3.sub h4).sub_const (v * log v)

theorem threshold_strict : StrictMonoOn shortThreshold (Set.Icc (5/2) 3) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) threshold_continuous.continuousOn ?_
  intro r hr
  rw [interior_Icc] at hr
  obtain ⟨hl,hu⟩ := hr
  have h1 : 0 < r-5/2 := by linarith
  have h2 : 0 < r-2 := by linarith
  have h3 : 0 < r-1 := by linarith
  have h4 : 0 < r := by linarith
  have he := ((entropy_derivative (5/2) (3/2) r h1 (by norm_num)).const_add
    (3/2*log 2)).sub (entropy_derivative 2 2 r h2 (by norm_num))
  change 0 < deriv (fun x => 3/2*log 2 + jointEntropy (x-5/2) (3/2) - jointEntropy (x-2) 2) r
  refine lt_of_lt_of_eq ?_ he.deriv.symm
  rw [show r-5/2+3/2 = r-1 by ring,sub_add_cancel]
  have hh := Real.log_lt_log (mul_pos h1 h4)
    (show (r-5/2)*r < (r-1)*(r-2) by nlinarith)
  rw [log_mul h1.ne' h4.ne',log_mul h3.ne' h2.ne'] at hh
  linarith

end NearCube
