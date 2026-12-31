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

theorem inside_estimate {δ v b d c : ℝ}
    (hr : 2/3 ≤ r) (hr' : r < 1)
    (hd : 0 < δ) (hd' : δ < 0.001)
    (hv : 0.78 ≤ v) (hv' : v ≤ 1)
    (hb : r ≤ b) (hb' : b ≤ 2-r)
    (ha : 0 ≤ A) (ha' : A ≤ 2*(1-r))
    (hx : d ≤ r+(1-r)*b) (hy : 0 ≤ c) (hy' : c ≤ 2)
    (h1 : v*r ≤ |(1-v)*c + v*b - d - v*(1-δ)*(b-A)|)
    (h2 : v*r ≤ |(1-v)*(2-c) + v*(2-b) - (2-d) -
      v*(1-δ)*((2-b)-(2*(1-r)-A))|) :
    d ≤ 2-0.78*(2+r-A)+2*δ := by
  let R₁ := (1-v)*c + v*b - d - v*(1-δ)*(b-A)
  let R₂ := (1-v)*(2-c) + v*(2-b) - (2-d) -
    v*(1-δ)*((2-b)-(2*(1-r)-A))
  change v*r ≤ |R₁| at h1
  change v*r ≤ |R₂| at h2
  have hr0 : 0 < r := by linarith only [hr]
  have hv0 : 0 < v := by linarith only [hv]
  have hvr : 0.52 ≤ v*r := by
    linarith only [mul_le_mul_of_nonneg_right hv hr0.le, hr]
  have herr (t : ℝ) (ht : t ≤ 2) : v*δ*t ≤ 2*δ := by
    have hu : v*δ ≤ δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hv' hd.le
    calc
      v*δ*t ≤ v*δ*2 := mul_le_mul_of_nonneg_left ht (mul_nonneg hv0.le hd.le)
      _ ≤ 2*δ := by linarith only [hu]
  have hcell : d ≤ 4/3 := by
    have hbu : b ≤ 4/3 := by linarith only [hb', hr]
    have hp := mul_le_mul_of_nonneg_left hbu (sub_nonneg.mpr hr'.le)
    nlinarith only [hx, hp, hr]
  have hR₂ : R₂ < v*r := by
    have hk : (2-b)-(2*(1-r)-A) ≤ 2 := by
      linarith only [hb, hr, ha']
    have he := herr _ hk
    have hc := mul_nonneg (sub_nonneg.mpr hv') hy
    have hA := mul_nonneg hv0.le ha
    calc
      R₂ = d - (1-v)*c - 2*(v*r) - v*A +
          v*δ*((2-b)-(2*(1-r)-A)) := by
        dsimp only [R₂]
        ring
      _ < v*r := by
        linarith only [hcell, hc, hA, he, hvr, hd']
  have hR₂neg : R₂ ≤ -(v*r) := by
    by_contra! h
    exact (not_lt_of_ge h2) (abs_lt.mpr ⟨h, hR₂⟩)
  have hsum : R₁ + R₂ = -2*(v*r) + 2*(v*r*δ) := by
    dsimp only [R₁, R₂]
    ring
  have hR₁low : -(v*r) < R₁ := by
    linarith only [hsum, hR₂neg, mul_pos (mul_pos hv0 hr0) hd]
  have hR₁ : v*r ≤ R₁ := by
    by_contra! h
    exact (not_lt_of_ge h1) (abs_lt.mpr ⟨hR₁low, h⟩)
  have hk : b-A ≤ 2 := by linarith only [hb', hr, ha]
  have he := herr _ hk
  have hc := mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr hv')
  have hw : 0 ≤ 2+r-A := by linarith only [hr, ha']
  have hweight := mul_le_mul_of_nonneg_right hv hw
  calc
    d ≤ d + (R₁ - v*r) := le_add_of_nonneg_right (sub_nonneg.mpr hR₁)
    _ = (1-v)*c - v*(r-A) + v*δ*(b-A) := by
      dsimp only [R₁]
      ring
    _ ≤ (1-v)*2 - v*(r-A) + 2*δ := by
      linarith only [hc, he]
    _ = 2-v*(2+r-A)+2*δ := by ring
    _ ≤ 2-0.78*(2+r-A)+2*δ := by
      linarith only [hweight]

end NearCube
