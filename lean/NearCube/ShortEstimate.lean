-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortLimits
public import NearCube.ShortChoose

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open Real

variable {m k s h n j l : ℕ → ℕ} {r x u v b d : ℝ}

theorem atScale.choose (hn : atScale k n r) (hj : atScale k j u)
    (hk : Tendsto k atTop atTop) (hj' : 0 < u) (hr : u < r) :
    Tendsto (fun i => log ((n i).choose (j i)) / (k i:ℝ)) atTop
      (𝓝 (jointEntropy u (r-u))) := by
  have hl := hn.sub hj hr
  have hv := sub_pos.mpr hr
  have he : Continuous (fun p : ℝ × ℝ => jointEntropy p.1 p.2) := by
    unfold jointEntropy
    fun_prop
  have hc : Tendsto (fun i => jointEntropy ((j i:ℝ)/k i) (((n i - j i:ℕ):ℝ)/k i))
      atTop (𝓝 (jointEntropy u (r-u))) :=
    (he.tendsto (u,r-u)).comp (Tendsto.prodMk_nhds hj hl)
  have hlog := (((hn.log_zero hk (hj'.trans hr)).sub (hj.log_zero hk hj')).sub
    (hl.log_zero hk hv)).div_const 2
  have h8 : Tendsto (fun i => log 8 / (k i:ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun i => (k i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
    simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero] using ht.inv_tendsto_atTop.const_mul (log 8)
  have hupper := hc.add hlog
  simp only [sub_zero,zero_div,add_zero] at hupper
  have hlower := hupper.sub h8
  rw [sub_zero] at hlower
  have hi : ∀ᶠ i in atTop, 0 < k i ∧ 0 < j i ∧ 0 < n i - j i := by
    exact (hk.eventually (eventually_gt_atTop 0)).and
      (((hj.grows hk hj').eventually (eventually_gt_atTop 0)).and
      ((hl.grows hk hv).eventually (eventually_gt_atTop 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_ <;>
    filter_upwards [hi] with i hi' <;>
    obtain ⟨hk0,hj0,hl0⟩ := hi' <;>
    have h0 := joint_choose hj0 hl0 (show n i = j i + (n i-j i) by omega) <;>
    dsimp only at h0 ⊢ <;>
    have ht := joint_scale (d := k i) (u := j i) (v := (n i-j i:ℕ))
      (by positivity) (by positivity) (by positivity) <;>
    have hk1 : (0:ℝ) < k i := by positivity
  · field_simp
    linarith [h0.1]
  field_simp
  linarith [h0.2]

end NearCube
