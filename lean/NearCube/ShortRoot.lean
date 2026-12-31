-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortRate

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open Real

variable {u v p x r : ℝ}

theorem joint_scale {d : ℝ} (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    d * jointEntropy (u/d) (v/d) = jointEntropy u v := by
  unfold jointEntropy
  rw [← add_div,log_div (add_pos hu hv).ne' hd.ne',log_div hu.ne' hd.ne',
    log_div hv.ne' hd.ne']
  field_simp
  ring

theorem threshold_low : shortThreshold (5/2) < 0 := by
  have h : log ((2:ℝ)^3 * 4^4) < log ((5:ℝ)^5) :=
    log_lt_log (by norm_num) (by norm_num)
  rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow,log_pow] at h
  push_cast at h
  have hj : 2 * jointEntropy (5/2-2) 2 = jointEntropy 1 4 := by
    convert joint_scale (d := 2) (u := 1) (v := 4) (by norm_num) (by norm_num) (by norm_num)
      using 2 <;> norm_num
  have hz : jointEntropy (5/2-5/2) (3/2) = 0 := by simp [jointEntropy]
  rw [shortThreshold,hz]
  rw [show jointEntropy 1 4 = (1+4)*log (1+4) - 1*log 1 - 4*log 4 from rfl,show (1:ℝ)+4 = 5 by norm_num,log_one] at hj
  linarith

theorem threshold_high : 0 < shortThreshold (13/5) := by
  have h : log ((15:ℝ)^15 * 26^26) < log ((2:ℝ)^15 * 16^16 * 6^6 * 20^20) :=
    log_lt_log (by positivity) (by norm_num)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  push_cast at h
  have h1 : 10 * jointEntropy (13/5-5/2) (3/2) = jointEntropy 1 15 := by
    convert joint_scale (d := 10) (u := 1) (v := 15) (by norm_num) (by norm_num) (by norm_num)
      using 2 <;> norm_num
  have h2 : 10 * jointEntropy (13/5-2) 2 = jointEntropy 6 20 := by
    convert joint_scale (d := 10) (u := 6) (v := 20) (by norm_num) (by norm_num) (by norm_num)
      using 2 <;> norm_num
  unfold shortThreshold
  rw [show jointEntropy 1 15 = (1+15)*log (1+15) - 1*log 1 - 15*log 15 from rfl,show (1:ℝ)+15 = 16 by norm_num,log_one] at h1
  rw [show jointEntropy 6 20 = (6+20)*log (6+20) - 6*log 6 - 20*log 20 from rfl,show (6:ℝ)+20 = 26 by norm_num] at h2
  linarith

theorem threshold_root :
    ∃! r, r ∈ Set.Ioo (5/2) (13/5) ∧ shortThreshold r = 0 := by
  obtain ⟨r,hr,he⟩ := intermediate_value_Ioo (show (5:ℝ)/2 ≤ 13/5 by norm_num)
    threshold_continuous.continuousOn (show (0:ℝ) ∈ Set.Ioo (shortThreshold (5/2))
      (shortThreshold (13/5)) from ⟨threshold_low,threshold_high⟩)
  refine ⟨r,⟨hr,he⟩,?_⟩
  rintro s ⟨hs,hs'⟩
  apply threshold_strict.injOn _ _ (hs'.trans he.symm)
  · exact ⟨hs.1.le,hs.2.le.trans (by norm_num)⟩
  exact ⟨hr.1.le,hr.2.le.trans (by norm_num)⟩

end NearCube
