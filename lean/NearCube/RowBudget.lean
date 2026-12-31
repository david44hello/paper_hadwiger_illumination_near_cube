-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Frames

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem row_budget {r e D t S L tstar : ℝ}
    (hr : 2/3 ≤ r) (he : 0 < e) (her : r+e = 1)
    (hd : e ≤ D) (ht : 0 ≤ t) (hS : r*(2+t) ≤ S) (hS' : S ≤ 2-D+0.26*t)
    (hL : L ≤ S) (hT : r*(2+tstar) ≤ L) :
    let ξ := (D-e)/e
    let T := (2*e-D)/(r-0.26)
    D ≤ 2*e ∧ 0 ≤ ξ ∧ ξ ≤ 1 ∧ (r-0.26)*T = e*(1-ξ) ∧
      L ≤ 2*r+r*T ∧ tstar ≤ T ∧ T < 0.82 := by
  intro ξ T
  have hr0 : 0 < r := by linarith only [hr]
  have hden : 0 < r - 0.26 :=
    sub_pos.mpr (lt_of_lt_of_le (by norm_num : (0.26 : ℝ) < 2/3) hr)
  have hbudget : (r-0.26)*t ≤ 2*e-D := by
    linarith only [hS, hS', her]
  have hD : D ≤ 2*e := by
    linarith only [hbudget, mul_nonneg hden.le ht]
  have hξ0 : 0 ≤ ξ := div_nonneg (sub_nonneg.mpr hd) he.le
  have hξ1 : ξ ≤ 1 := by
    change (D-e)/e ≤ 1
    apply (div_le_iff₀ he).2
    linarith only [hD]
  have hξeq : ξ*e = D-e := div_mul_cancel₀ (D-e) he.ne'
  have hTeq : (r-0.26)*T = 2*e-D := by
    rw [mul_comm]
    exact div_mul_cancel₀ (2*e-D) hden.ne'
  have htT : t ≤ T := by
    change t ≤ (2*e-D)/(r-0.26)
    apply (le_div_iff₀ hden).2
    rw [mul_comm]
    exact hbudget
  have hL' : L ≤ 2*r+r*T := by
    have hc : 0.26*t ≤ 0.26*T :=
      mul_le_mul_of_nonneg_left htT (by norm_num)
    linarith only [hL, hS', hc, hTeq, her]
  refine ⟨hD, hξ0, hξ1, ?_, hL', ?_, ?_⟩
  · linarith only [hTeq, hξeq]
  · by_contra! h
    have hmul : r*T < r*tstar := mul_lt_mul_of_pos_left h hr0
    linarith only [hmul, hT, hL']
  · change (2*e-D)/(r-0.26) < 0.82
    apply (div_lt_iff₀ hden).2
    calc
      2*e-D ≤ (1 : ℝ)/3 := by linarith only [hd, her, hr]
      _ < 0.82*(2/3-0.26) := by norm_num
      _ ≤ 0.82*(r-0.26) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hr _) (by norm_num)

end NearCube
