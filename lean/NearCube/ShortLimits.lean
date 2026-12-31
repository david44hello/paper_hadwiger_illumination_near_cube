-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortSupport

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open Real

variable {m k s h n j l : ℕ → ℕ} {r x u v b d : ℝ}

def atScale (k m : ℕ → ℕ) (r : ℝ) :=
  Tendsto (fun i => (m i : ℝ) / k i) atTop (𝓝 r)

theorem atScale.sub (hu : atScale k m u) (hv : atScale k n v) (h : v < u) :
    atScale k (fun i => m i - n i) (u-v) := by
  unfold atScale at *
  refine (hu.sub hv).congr' ?_
  filter_upwards [hv.eventually_lt hu h] with i hi
  have hmn : n i ≤ m i := by
    by_contra! he
    exact hi.not_ge (div_le_div_of_nonneg_right (by exact_mod_cast he.le) (by positivity))
  rw [Nat.cast_sub hmn,sub_div]

theorem atScale.grows (hu : atScale k m u) (hf : Tendsto k atTop atTop) (hp : 0 < u) :
    Tendsto m atTop atTop := by
  have hc : Tendsto (fun i => (k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hf
  have hm : Tendsto (fun i => (m i : ℝ)) atTop atTop := by
    unfold atScale at hu
    refine (hu.pos_mul_atTop hp hc).congr' ?_
    filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ (by positivity)
  exact tendsto_atTop.2 fun N => (hm.eventually (eventually_ge_atTop (N:ℝ))).mono
    fun i hi => by exact_mod_cast hi

theorem atScale.log_zero (hu : atScale k m u) (hf : Tendsto k atTop atTop) (hp : 0 < u) :
    Tendsto (fun i => log (m i) / (k i : ℝ)) atTop (𝓝 0) := by
  have hg := hu.grows hf hp
  have hc : Tendsto (fun i => (m i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hg
  have he : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hl := (he.comp hc).mul hu
  rw [zero_mul] at hl
  refine hl.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply]
  exact div_mul_div_cancel₀ (by positivity)

theorem atScale.half (hu : atScale k m u) (hf : Tendsto k atTop atTop) :
    atScale k (fun i => m i / 2) (u/2) := by
  have hc : Tendsto (fun i => (k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hf
  unfold atScale at *
  have h0 := (hu.div_const 2).sub hc.inv_tendsto_atTop
  rw [sub_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 (hu.div_const 2) ?_ ?_
  · filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
    have hi' : (0:ℝ) < k i := by positivity
    have hl : (m i:ℝ) ≤ 2 * ((m i/2:ℕ):ℝ) + 1 := by exact_mod_cast (show m i ≤ 2*(m i/2)+1 by omega)
    simp only [Pi.inv_apply]
    field_simp
    linarith
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
  have hi' : (0:ℝ) < k i := by positivity
  have hl : 2 * ((m i/2:ℕ):ℝ) ≤ m i := by exact_mod_cast (show 2*(m i/2) ≤ m i by omega)
  field_simp
  linarith

end NearCube
