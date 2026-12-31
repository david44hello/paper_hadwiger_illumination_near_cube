-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma depth_ratio_bound {d H : ℝ} (hr : 2/3 ≤ r)
    (hd' : d ≤ 1/2) (ha : 0 ≤ A) (ha' : A < 2*(1-r))
    (had : A < 2*d) (he : H+d ≤ 2-0.78*(2+r-A)) :
    H / (r-d+A) ≤ 1.34*(1-r)-0.34 := by
  have hden : 0 < r-d+A := by
    linarith only [hr, hd', ha]
  have hhalf : 0 < r+A/2 := by
    linarith only [hr, ha]
  have hnum : H ≤ 0.78*A-0.34+0.78*(1-r)-d := by
    norm_num at he ⊢
    linarith only [he]
  have hgap : 0 ≤ (r+A) - (0.78*A-0.34+0.78*(1-r)) := by
    norm_num
    linarith only [hr, ha]
  have hdiff : 0 ≤ d-A/2 := by
    linarith only [had]
  have hcoef : 0 ≤ 0.28 - (1.34*(1-r)-0.34)/2 := by
    norm_num
    linarith only [hr]
  calc
    H / (r-d+A)
        ≤ (0.78*A-0.34+0.78*(1-r)-d) / (r-d+A) :=
          div_le_div_of_nonneg_right hnum hden.le
    _ ≤ (0.28*A-0.34+0.78*(1-r)) / (r+A/2) := by
      apply (div_le_div_iff₀ hden hhalf).2
      have hprod := mul_nonneg hdiff hgap
      norm_num at hprod ⊢
      nlinarith only [hprod]
    _ ≤ 1.34*(1-r)-0.34 := by
      apply (div_le_iff₀ hhalf).2
      have hprod := mul_nonneg (sub_nonneg.mpr ha'.le) hcoef
      norm_num at hprod ⊢
      nlinarith only [hprod]

private lemma depth_quadratic_bound {e : ℝ} (he : e ≤ 1/3) :
    1/2 + (1.34*e-0.34)*(1/2-e) < 0.52 := by
  have hdiff : 0 ≤ 1/3-e := sub_nonneg.mpr he
  have hcoef : 0 ≤ 1.01-1.34*(1/3+e) := by
    norm_num
    linarith only [he]
  calc
    1/2 + (1.34*e-0.34)*(1/2-e)
        ≤ 1/2 + (1.34*(1/3)-0.34)*(1/2-1/3) := by
          have hprod := mul_nonneg hdiff hcoef
          norm_num at hprod ⊢
          nlinarith only [hprod]
    _ < 0.52 := by norm_num

theorem depth_numeric {d H c M : ℝ} (hr : 2/3 ≤ r) (hr' : r < 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1/2) (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (ha : 0 ≤ A) (ha' : A < 2*(1-r))
    (hchoice : A ≤ 0.101 ∨ A < 2*d)
    (hdepth : 0 ≤ H+d) (he : H+d ≤ 2-0.78*(2+r-A))
    (hmot : 0 ≤ H → M ≤ c + H / min (r+d) (r-d+A) * (r-c))
    (hout : H < 0 → A ≤ 0.101) : M ≤ 0.52 := by
  have hsmall : H+d ≤ 0.78*A-0.08 := by
    norm_num at he ⊢
    linarith only [hr, he]
  have hA : 0.101 < A := by
    norm_num at hsmall ⊢
    linarith only [hdepth, hsmall]
  have hH : 0 ≤ H := by
    exact le_of_not_gt fun h => (not_le_of_gt hA) (hout h)
  have had : A < 2*d := hchoice.resolve_left (not_le_of_gt hA)
  have hmin : r-d+A ≤ r+d := by
    linarith only [had]
  have hratio := depth_ratio_bound hr hd' ha ha' had he
  have hm := hmot hH
  rw [min_eq_right hmin] at hm
  have hrc : 0 ≤ r-c := by
    linarith only [hr, hc']
  have hcoef : 0 ≤ 1-(1.34*(1-r)-0.34) := by
    norm_num
    linarith only [hr]
  have hethird : 1-r ≤ 1/3 := by
    linarith only [hr]
  calc
    M ≤ c + H / (r-d+A) * (r-c) := hm
    _ ≤ c + (1.34*(1-r)-0.34)*(r-c) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hratio hrc)
    _ ≤ 1/2 + (1.34*(1-r)-0.34)*(1/2-(1-r)) := by
      have hprod := mul_nonneg (sub_nonneg.mpr hc') hcoef
      norm_num at hprod ⊢
      nlinarith only [hprod]
    _ ≤ 0.52 := (depth_quadratic_bound hethird).le

end NearCube
