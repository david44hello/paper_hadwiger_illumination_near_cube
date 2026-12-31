-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Frames

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem trial_surplus {r e ξ T L S Tstar Ts Y E J : ℝ}
    (hr : 2/3 ≤ r) (he : 0 < e) (her : r + e = 1)
    (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) (ht : (r-0.26)*T = e*(1-ξ))
    (hl : L ≤ 2*r+r*T) (hs : L ≤ S)
    (hstar : r*(2+Tstar) ≤ L) (hts : r*(2+Ts) ≤ S)
    (hc1 : S ≤ Y+E+0.26*J)
    (hc2 : 0.75*J ≤ S+L-2*(2*r+(r-0.26)*T)+0.25*(Ts+Tstar)) :
    e*(0.069+0.59*ξ) < Y+E-(1-e/2)*L := by
  have hrpos : 0 < r := by linarith only [hr]
  have hT : 0 ≤ T := by
    by_contra! hneg
    have hp : 0 < r - 0.26 := by
      norm_num
      linarith only [hr]
    have h := mul_neg_of_pos_of_neg hp hneg
    rw [ht] at h
    exact (not_lt_of_ge (mul_nonneg he.le (sub_nonneg.mpr h1))) h
  have hstar' : Tstar ≤ T := by
    refine le_of_mul_le_mul_left ?_ hrpos
    linear_combination hstar + hl
  have hts' : Ts ≤ T + 2*(S-L) := by
    refine le_of_mul_le_mul_left ?_ hrpos
    have hgap := mul_nonneg (show 0 ≤ 2*r-1 by linarith only [hr])
      (sub_nonneg.mpr hs)
    linear_combination hts + hl + hgap
  have hslack := mul_nonneg (show 0 ≤ 1-e by linarith only [her, hr])
    (sub_nonneg.mpr hl)
  have hsurplus :
      e/2*(2*r+r*T) - 0.3536*T ≤ Y+E-(1-e/2)*L := by
    norm_num at hc1 hc2 ⊢
    linear_combination hc1 + (26 / 75) * hc2 + (13 / 150) * hts' +
      (13 / 150) * hstar' + (12 / 25) * hs + (29 / 150) * hl +
      (1 / 2) * hslack
  have hcoeff : 0.3536-r*e/2 ≤ 0.597*(r-0.26) := by
    norm_num
    nlinarith only [hr, her, mul_le_mul_of_nonneg_right hr he.le]
  have hbound := mul_le_mul_of_nonneg_right hcoeff hT
  rw [mul_assoc (0.597 : ℝ) (r-0.26) T, ht] at hbound
  have hgain : 0.069+0.59*ξ < r-0.597*(1-ξ) := by
    norm_num
    linarith only [hr, h0]
  have hx := mul_lt_mul_of_pos_left hgain he
  norm_num at hx hbound hsurplus ⊢
  linear_combination hx + hbound + hsurplus

end NearCube
