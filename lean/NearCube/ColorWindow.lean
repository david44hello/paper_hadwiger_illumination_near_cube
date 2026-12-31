-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ColorScale
public import NearCube.ColorCross
public import NearCube.ColorFinite
public import NearCube.CodeDensity

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

/-- Each fixed pair of powers with R larger gives an eventual lower
bound, valid at every large length, on the packing density. -/
theorem density_pack (hs : 0 < s) (hb : 0 < b) (ht : 1 < colorStep s b) :
    ∀ᶠ m in atTop, blockRatio s b / colorStep s b ≤ sphereDensity codeSize m := by
  have hR := (one_lt_div (by positivity : (0:ℝ) < 2^s)).mp ht
  have hq := positive_ratio hs hb
  have hq' : blockRatio s b < 1 :=
    (div_lt_one (sub_pos.mpr (one_lt_pow₀ (by norm_num) hb.ne'))).mpr (by linarith)
  obtain ⟨J,hJ⟩ := pack_cross hq hq' ht
  filter_upwards [eventually_ge_atTop (2^(s*J))] with m hm
  let e := Nat.log 2 (m+1)
  have he : s*J ≤ e := Nat.le_log_of_pow_le (by decide : 1 < 2) (hm.trans (Nat.le_succ m))
  obtain ⟨hl,hu⟩ := dyadic_scale m
  rw [pow_succ,mul_comm] at hu
  obtain ⟨j,hj,hc,hg⟩ := hJ _ _ (by positivity) hl hu
  have hscale := step_scale ((Nat.mul_le_mul_left s hj).trans he) b
  rw [hscale] at hc hg
  have hcode := color_pack hb hR hc
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^m)).mpr
  refine (mul_le_mul_of_nonneg_left hcode
    (div_pos hq (positive_step s b)).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hg (by positivity)

/-- With R smaller, the construction gives an eventual upper bound on
the covering density, again at every large length. -/
theorem density_cover (hb : 0 < b) (ht : colorStep s b < 1) :
    ∀ᶠ m in atTop, sphereDensity coverSize m ≤ blockRatio s b / colorStep s b := by
  have hR := (div_lt_one (by positivity : (0:ℝ) < 2^s)).mp ht
  have hq : 1 < blockRatio s b :=
    (one_lt_div (sub_pos.mpr (one_lt_pow₀ (by norm_num) hb.ne'))).mpr (by linarith)
  obtain ⟨J,hJ⟩ := cover_cross hq (positive_step s b) ht
  filter_upwards [eventually_ge_atTop (2^(s*J))] with m hm
  let e := Nat.log 2 (m+1)
  have he : s*J ≤ e := Nat.le_log_of_pow_le (by decide : 1 < 2) (hm.trans (Nat.le_succ m))
  obtain ⟨hl,hu⟩ := dyadic_scale m
  have h2 : (2:ℝ)^(e+1) ≤ 2*((m:ℝ)+1) := by
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left hl (by norm_num)
  obtain ⟨j,hj,hc,hg⟩ := hJ _ _ (by positivity) hu h2
  have hscale := step_scale ((Nat.mul_le_mul_left s hj).trans (Nat.le_succ_of_le he)) b
  rw [hscale] at hc hg
  have hcode := color_cover hb hR hc
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^m)).mpr
  refine (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (coverSize m))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hcode (div_pos (zero_lt_one.trans hq) (positive_step s b)).le

end NearCube
