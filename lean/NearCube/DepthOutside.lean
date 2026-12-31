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

theorem outside_estimate {M δ v b d c : ℝ}
    (hr : 2/3 ≤ r) (hr' : r < 1) (hM : 0.52 < M) (hMr : M ≤ r)
    (hd : 0 < δ) (hd' : δ < 0.001)
    (hv : v = max 0.78 ((M-0.2*δ)/r))
    (hb : r ≤ b) (hb' : b ≤ 2-r)
    (hx : 0 ≤ d) (hx' : d ≤ M) (hy : 0 ≤ c) (hy' : c ≤ 2) :
    0.78 ≤ v ∧ v ≤ 1 ∧
    |(1-v)*c + v*b - d - v*(1-δ)*b| < v*r ∧
    |v*b - M - v*(1-δ)*(b-(2-r))| < v*r := by
  have hr0 : 0 < r := by linarith only [hr]
  have hv0 : 0.78 ≤ v := by
    rw [hv]
    exact le_max_left _ _
  have hMv : M - 0.2*δ ≤ v*r := by
    apply (div_le_iff₀ hr0).mp
    rw [hv]
    exact le_max_right _ _
  have hv_cases : v = 0.78 ∨ v*r = M-0.2*δ := by
    rw [hv]
    rcases le_total ((M-0.2*δ)/r) 0.78 with h | h
    · exact Or.inl (max_eq_left h)
    · right
      rw [max_eq_right h, div_mul_cancel₀ _ hr0.ne']
  refine ⟨hv0, ?_⟩
  norm_num at hM hd' hv0 hMv hv_cases
  have hvpos : 0 < v := by linarith only [hv0]
  have hpair : v ≤ 1 ∧ v*(2-2*r) < M := by
    rcases hv_cases with he | he
    · rw [he]
      constructor
      · norm_num
      · linarith only [hr, hM]
    · constructor
      · apply le_of_mul_le_mul_right _ hr0
        linarith only [he, hd, hMr]
      · have hle : 2-2*r ≤ r := by linarith only [hr]
        linarith only [mul_le_mul_of_nonneg_left hle hvpos.le, he, hd]
  obtain ⟨hv1, hvM⟩ := hpair
  have hvr : 13/25 ≤ v*r := by
    linarith only [hv0, mul_le_mul_of_nonneg_left hr hvpos.le]
  have hvb : 1/5 < v*b := by
    linarith only [hvr, mul_le_mul_of_nonneg_left hb hvpos.le]
  have hδb : 1/5*δ < v*δ*b := by
    linarith only [mul_lt_mul_of_pos_right hvb hd]
  have hvδ : 0 < v*δ := mul_pos hvpos hd
  have hsmall : v*δ*(2-r) ≤ 1/500 := by
    have hle : 2-r ≤ 2 := by linarith only [hr]
    linarith only [mul_le_mul_of_nonneg_left hle hvδ.le,
      mul_le_mul_of_nonneg_right hv1 hd.le, hd']
  have hsmall' : v*δ*b ≤ v*δ*(2-r) :=
    mul_le_mul_of_nonneg_left hb' hvδ.le
  have hvc : 0 ≤ 1-v := sub_nonneg.mpr hv1
  refine ⟨hv1, abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith only [mul_nonneg hvc hy, hδb, hMv, hx']
  · linarith only [mul_le_mul_of_nonneg_left hy' hvc, hx,
      hsmall, hsmall', hv0, hvr]
  · linarith only [hv0, hMr, hr', hsmall, hδb, hd]
  · linarith only [hvM, hsmall']

end NearCube
