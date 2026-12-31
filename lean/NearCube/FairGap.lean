-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateLarge
public import NearCube.RateEnvelope

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

theorem tilt_small_cost (ht : 0 ≤ t) (ha : t ≤ a) :
    Real.exp (-t*a) ≤ 2 * tiltZ t := by
  have he : Real.exp (-t) ≤ 1-t+t^2 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    have hp : 0 ≤ 1-t+t^2 := by nlinarith [sq_nonneg (t-1/2)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hp,
      pow_nonneg ht 3]
  rw [neg_mul,Real.exp_neg,← one_div,tiltZ,← mul_div_assoc,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have h := mesh_den ht
  have hh : 1 + t^2 ≤ Real.exp (t*a) := by nlinarith [Real.add_one_le_exp (t*a)]
  nlinarith [mul_le_mul_of_nonneg_right hh (zero_le_one.trans h),
    mul_le_mul_of_nonneg_right h (sq_nonneg t)]

theorem tilt_gap {u h : ℝ} (hl : 0 < l) (ht : l ≤ t) (hu : u + h ≤ a)
    (hh : 0 < h) (hr : t ≤ u ∨ alphaStar ≤ u) :
    Real.exp (-t*a) ≤ 2 * Real.exp (-(l*h)) * tiltZ t := by
  have hp : 0 < alphaStar := by linarith [alpha_star_bounds.1]
  have ht0 := hl.le.trans ht
  have he : Real.exp (-t*u) ≤ 2 * tiltZ t := by
    rcases hr with h1|h1
    · exact tilt_small_cost ht0 h1
    have hm := rate_majorant hp ht0
    rw [(rate_max hp).2.2.mpr le_rfl] at hm
    exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h1 (neg_nonpos.mpr ht0))) hm
  have h1 : -t*a ≤ -(l*h) + -t*u := by nlinarith
  refine (Real.exp_le_exp.mpr h1).trans ?_
  rw [Real.exp_add]
  exact (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq (by ring)

theorem large_mean_parameter (hb : 1/5 < b) :
    ∃ L : ℝ, 0 < L ∧ Real.exp (-L*(b/4)) ≤ tiltZ L * (b/2) := by
  obtain ⟨L,hL,hp⟩ := large_tilt (show 0 < b/16 by linarith)
  have hz : tiltZ L ≤ 1 := by
    rw [tiltZ,div_le_iff₀ (by positivity)]
    linarith [Real.exp_pos (-L)]
  have hd := mesh_pos hL.le
  refine ⟨L,hL,?_⟩
  rw [show -L*(b/4) = (4:ℕ) * (-L*(b/16)) by norm_num;ring, Real.exp_natCast_mul]
  calc
    _ = Real.exp (-L*(b/16)) * Real.exp (-L*(b/16))^3 := by ring
    _ ≤ (tiltZ L / 2) * (1/2)^3 := by
      gcongr
      linarith
    _ ≤ _ := by nlinarith

end NearCube
