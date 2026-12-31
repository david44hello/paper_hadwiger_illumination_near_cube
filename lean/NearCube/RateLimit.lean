-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open Real in
private lemma tendsto_log_correction (r a b : ℝ) :
    Tendsto (fun m : ℕ => r + (a / (m : ℝ) + b * (Real.log m / (m : ℝ))))
      atTop (𝓝 r) := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hl : Tendsto (fun m : ℕ => Real.log m / (m : ℝ)) atTop (𝓝 0) :=
    hlog.comp ht
  have ha : Tendsto (fun m : ℕ => a / (m : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using
      ht.inv_tendsto_atTop.const_mul a
  have hr : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) :=
    tendsto_const_nhds
  simpa only [mul_zero, add_zero] using hr.add (ha.add (hl.const_mul b))

theorem rate_limit {R c C : ℝ} (hR : 0 < R) (hc : 0 < c) (hC : 0 < C)
    (N : ℕ → ℕ)
    (hb : ∀ᶠ m : ℕ in atTop,
      c * R^m / m ≤ N m ∧ (N m : ℝ) ≤ C * (m:ℝ)^3 * Real.log m * R^m) :
    Tendsto (fun m : ℕ => (N m : ℝ) ^ ((m : ℝ)⁻¹)) atTop (𝓝 R) := by
  have hpos : ∀ᶠ m : ℕ in atTop, 0 < (m : ℝ) ∧ 0 < (N m : ℝ) := by
    filter_upwards [hb, eventually_gt_atTop (0 : ℕ)] with m h hm
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    exact ⟨hm', lt_of_lt_of_le (div_pos (mul_pos hc (pow_pos hR m)) hm') h.1⟩
  have hlim : Tendsto (fun m : ℕ => Real.log (N m) / (m : ℝ))
      atTop (𝓝 (Real.log R)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_log_correction (Real.log R) (Real.log c) (-1))
      (tendsto_log_correction (Real.log R) (Real.log C) 4) ?_ ?_
    · filter_upwards [hb, hpos] with m h hp
      have hm : 0 < (m : ℝ) := hp.1
      have hpow : 0 < R ^ m := pow_pos hR m
      have hlo : 0 < c * R ^ m / (m : ℝ) :=
        div_pos (mul_pos hc hpow) hm
      calc
        Real.log R + (Real.log c / (m : ℝ) +
            (-1) * (Real.log m / (m : ℝ))) =
            Real.log (c * R ^ m / (m : ℝ)) / (m : ℝ) := by
          rw [Real.log_div (mul_pos hc hpow).ne' hm.ne',
            Real.log_mul hc.ne' hpow.ne', Real.log_pow]
          field_simp [hm.ne'] <;> ring
        _ ≤ Real.log (N m) / (m : ℝ) :=
          div_le_div_of_nonneg_right (Real.log_le_log hlo h.1) hm.le
    · filter_upwards [hb, hpos] with m h hp
      have hm : 0 < (m : ℝ) := hp.1
      have hpow : 0 < R ^ m := pow_pos hR m
      have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) := by
        linarith only [Real.log_le_sub_one_of_pos hm]
      have hu : (N m : ℝ) ≤ C * (m : ℝ) ^ 4 * R ^ m := by
        calc
          (N m : ℝ) ≤ C * (m : ℝ) ^ 3 * Real.log m * R ^ m := h.2
          _ ≤ C * (m : ℝ) ^ 3 * (m : ℝ) * R ^ m :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlogm
                (mul_pos hC (pow_pos hm 3)).le) hpow.le
          _ = C * (m : ℝ) ^ 4 * R ^ m := by ring
      calc
        Real.log (N m) / (m : ℝ) ≤
            Real.log (C * (m : ℝ) ^ 4 * R ^ m) / (m : ℝ) :=
          div_le_div_of_nonneg_right (Real.log_le_log hp.2 hu) hm.le
        _ = Real.log R + (Real.log C / (m : ℝ) +
            4 * (Real.log m / (m : ℝ))) := by
          rw [Real.log_mul (mul_pos hC (pow_pos hm 4)).ne' hpow.ne',
            Real.log_mul hC.ne' (pow_pos hm 4).ne']
          simp only [Real.log_pow, Nat.cast_ofNat]
          field_simp [hm.ne'] <;> ring
  have hexp : Tendsto (fun m : ℕ => Real.exp (Real.log (N m) / (m : ℝ)))
      atTop (𝓝 (Real.exp (Real.log R))) :=
    (Real.continuous_exp.tendsto (Real.log R)).comp hlim
  rw [Real.exp_log hR] at hexp
  refine hexp.congr' ?_
  filter_upwards [hpos] with m hp
  simp only [Real.rpow_def_of_pos hp.2, div_eq_mul_inv]

end NearCube
