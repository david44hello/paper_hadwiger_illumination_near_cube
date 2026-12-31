-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private theorem log_bound_mass {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (Real.log y - Real.log x) ≤ y - x := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hh
  apply (mul_le_mul_of_nonneg_left hh hx.le).trans
  rw [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one]

private theorem entropy_tangent {x y : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hy : 0 < y) (hy' : y < 1) :
    binaryH y - binaryH x ≤ (y-x) * Real.log ((1-x)/x) := by
  rw [Real.log_div (sub_pos.mpr hx').ne' hx.ne']
  unfold binaryH
  linarith [log_bound_mass hy hx,log_bound_mass (sub_pos.mpr hy') (sub_pos.mpr hx')]

theorem entropy_shift {p : ℝ} (hp : 0 < p) (hp' : p ≤ 0.15)
    {n k : ℕ} (hk : 1 ≤ k) (hl : (k:ℝ) < n*p) (hu : n*p ≤ k+1) :
    let r := (k:ℝ) / n
    0 ≤ (n:ℝ) * (binaryH p - binaryH r) ∧
      (n:ℝ) * (binaryH p - binaryH r) ≤ Real.log (2/p) := by
  intro r
  have hv : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_left (by linarith : (0:ℝ) < n*p) hp.le
  have he : (n:ℝ) * r = k := mul_div_cancel₀ _ hn.ne'
  have hr : r < p := by apply (mul_lt_mul_iff_right₀ hn).mp; linarith
  have hr' : p/2 ≤ r := by apply (mul_le_mul_iff_right₀ hn).mp; linarith
  have h0 : 0 < r := by linarith
  have h1 : r < 1 := by linarith
  have hp1 : p < 1 := by linarith
  have hlog (x : ℝ) (hx : 0 < x) (hx' : x ≤ 0.15) : 0 ≤ Real.log ((1-x)/x) :=
    Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
  constructor
  · apply mul_nonneg hn.le
    linarith [entropy_tangent hp hp1 h0 h1,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.le) (hlog p hp hp')]
  apply (mul_le_mul_of_nonneg_left (entropy_tangent h0 h1 hp hp1) hn.le).trans
  rw [← mul_assoc]
  refine (mul_le_of_le_one_left (hlog r h0 (hr.le.trans hp')) (by linarith)).trans ?_
  exact Real.log_le_log (div_pos (sub_pos.mpr h1) h0)
    ((div_le_div_iff₀ h0 hp).mpr (by nlinarith))

end NearCube
