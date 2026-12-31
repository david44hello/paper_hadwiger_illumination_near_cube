-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrimCombine
public import NearCube.CapLowLog

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {w : Fin n → ℝ} {δ q p u : ℝ}

theorem cap_log_one {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) : 1 ≤ capLog t := by
  unfold capLog
  linarith [Real.log_le_sub_one_of_pos ht]

theorem cap_scale_pos (h : CapLayer n r p δ u) : 0 < capScale r p δ := by
  have hp := h.hp
  have hr := h.hr
  have hd := h.hδ
  have h1 : 0 < capLog p := by linarith [cap_log_one hp h.compare.2.2]
  have h2 : 0 < capLog δ := by linarith [cap_log_one hd h.h1]
  unfold capScale capFactor
  positivity

theorem rare_lower (h : CapLayer n r p δ u) (hw : RareCap n r δ q w)
    (hu : u ≤ 24*q) : capScale r p δ ≤ 10^8*q := by
  have hh : δ * capFactor r p δ ≤ 2000000*q := by
    have hf : capFactor r p δ ≤ capLog p / capLog δ := min_le_right _ _
    by_cases hd : δ ≤ 200*u
    · have h1 : capLog p ≤ 200 * capLog δ := by
        have hh := Real.log_le_log h.hδ (show δ ≤ 200*p by linarith [h.compare.1])
        rw [Real.log_mul (by norm_num) h.hp.ne'] at hh
        have h2 := cap_log_one h.hδ h.h1
        unfold capLog at *
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 200)]
      have h2 : capFactor r p δ ≤ 200 := hf.trans
        ((div_le_iff₀ (by linarith [cap_log_one h.hδ h.h1])).mpr h1)
      linarith [mul_le_mul_of_nonneg_left h2 h.hδ.le,hw.hq]
    by_cases he : (r:ℝ)*δ ≤ 262144*q
    · have h1 : capFactor r p δ ≤ r := min_le_left _ _
      linarith [mul_le_mul_of_nonneg_left h1 h.hδ.le,hw.hq]
    obtain ⟨j,hj,hb,hc⟩ := trim_combine h hw hu (not_le.mp hd) (not_le.mp he)
    exact (mul_le_mul_of_nonneg_left hf h.hδ.le).trans
      (cap_low_log h.hp h.hδ h.h1 hw.hq (by linarith [hw.small]) hj hb hc)
  exact (min_le_right _ _).trans (by linarith [h.compare.2.1,hw.hq])

theorem cap_lower_order (h : CapLayer n r p δ u) :
    capScale r p δ * hammingVolume n r ≤ 2 * 10^8 * (capCount n p:ℝ) := by
  have hr := h.hr
  have hn := h.hn
  have hn' : 0 < n := by omega
  have hb : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos (show r ≤ n by omega)
  have he : (r:ℝ) < n*p := by linarith [h.size,h.hδ]
  let q := (capCount n p:ℝ) / n.choose r
  have hq : q*n.choose r = capCount n p := div_mul_cancel₀ _ hb.ne'
  have hu : u ≤ 24*q := by
    have ht : (n.choose r:ℝ)*r ≤ 24*n*(capCount n p:ℝ) := by
      exact_mod_cast cap_baseline hn' he (by omega)
    rw [← h.ratio,← hq] at ht
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n*n.choose r by positivity)
    linarith only [ht]
  have h1 : capScale r p δ ≤ 10^8*q := by
    by_cases hs : q ≤ 1/10^8
    · obtain ⟨w,hw,hw',hg⟩ := cap_rescale hn' p
      rw [h.size] at hg
      have hh : RareCap n r δ q w :=
        ⟨hw,hw',by rw [hg,hq],by linarith [h.hu],hs⟩
      exact rare_lower h hh hu
    · exact (min_le_left _ _).trans (by linarith)
  have h2 : (hammingVolume n r:ℝ) ≤ 2*n.choose r := by
    exact_mod_cast (layer_compare n r h.hn).2.1
  linarith only [mul_le_mul_of_nonneg_left h2 (cap_scale_pos h).le,
    mul_le_mul_of_nonneg_right h1 hb.le,hq]

end NearCube
