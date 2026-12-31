-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Frames

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private lemma boost_mul {ξ : ℝ} (hx : 0 < ξ) :
    endpointBoost ξ * ξ = 0.58 * ξ + 0.066 := by
  rw [endpointBoost, if_neg hx.ne', add_mul, div_mul_cancel₀ _ hx.ne']

private lemma boost_bound {ξ a b : ℝ} (hx : 0 ≤ ξ)
    (hz : 0 < a + 4/8)
    (hq : 0 < b * ξ^2 + (a + 0.58/8) * ξ + 0.066/8) :
    0 < a + b * ξ + endpointBoost ξ / 8 := by
  rcases eq_or_lt_of_le hx with h | h
  · subst ξ
    simpa [endpointBoost] using hz
  · refine pos_of_mul_pos_left ?_ hx
    calc
      0 < b * ξ^2 + (a + 0.58/8) * ξ + 0.066/8 := hq
      _ = (a + b * ξ + endpointBoost ξ / 8) * ξ := by
        rw [add_mul (a + b * ξ) (endpointBoost ξ / 8) ξ,
          div_mul_eq_mul_div, boost_mul h]
        ring

theorem gain_large {ξ : ℝ} (hx : 0 ≤ ξ) (hu : ξ ≤ 1) :
    0 < endpointBoost ξ ∧ 0 < 0.069 + 0.59*ξ - endpointBoost ξ * ξ := by
  rcases eq_or_lt_of_le hx with h | h
  · subst ξ
    norm_num [endpointBoost]
  · constructor
    · rw [endpointBoost, if_neg h.ne']
      positivity
    · rw [boost_mul h]
      ring_nf
      linarith only [hx, hu]

theorem gain_near {ξ h : ℝ} (hx : 0 ≤ ξ) (hu : ξ ≤ 1)
    (hh : 0 ≤ h) (hh' : h ≤ 0.15) :
    0 < 0.069+0.59*ξ+((5/6)*endpointBoost ξ-1.5)*h := by
  rcases le_total 0 ((5/6)*endpointBoost ξ-1.5) with hs | hs
  · have hbase : 0 < 0.069 + 0.59 * ξ := by
      ring_nf
      linarith only [hx, hu]
    exact add_pos_of_pos_of_nonneg hbase (mul_nonneg hs hh)
  · calc
      0 < -0.156 + 0.59 * ξ + endpointBoost ξ / 8 := by
        refine boost_bound hx (by norm_num) ?_
        have hsq := sq_nonneg (2360 * ξ - 167)
        ring_nf at hsq ⊢
        linarith only [hsq]
      _ = 0.069 + 0.59 * ξ + ((5/6)*endpointBoost ξ-1.5)*0.15 := by
        ring
      _ ≤ 0.069 + 0.59 * ξ + ((5/6)*endpointBoost ξ-1.5)*h :=
        add_le_add le_rfl (mul_le_mul_of_nonpos_left hh' hs)

theorem gain_far {ξ r T e L Y : ℝ} (hr : 2/3 ≤ r) (he : 0 < e) (her : r+e = 1)
    (hx : 0 ≤ ξ) (hu : ξ ≤ 1) (ht : (r-0.26)*T = e*(1-ξ))
    (hl : L ≤ 2*r+r*T) (hy : 2-e-0.25*T ≤ Y) :
    0 < Y-(1-e/2)*L+endpointBoost ξ*e/8 := by
  have hc : 5/6 ≤ 1-e/2 := by
    linarith only [hr, her]
  have hc0 : 0 ≤ 1-e/2 := by
    linarith only [hc]
  have hr0 : 0 < r - 0.26 := by
    ring_nf
    linarith only [hr]
  have hT : 0 ≤ T := by
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg hr0 hn
    rw [ht] at hneg
    exact (mul_nonneg he.le (sub_nonneg.mpr hu)).not_gt hneg
  have hratio : 0.25 + (1-e/2)*0.26 ≤ (70/61)*(r-0.26) := by
    ring_nf
    linarith only [hr, her]
  have hloss := mul_le_mul_of_nonneg_right hratio hT
  rw [mul_assoc (70/61) (r-0.26) T, ht] at hloss
  have hmain := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ e * (1 + ξ) by positivity)
  have hlinear :
      -0.315 + 1.98*ξ ≤ (5/6)*(1+ξ) - (70/61)*(1-ξ) := by
    ring_nf
    linarith only [hx]
  have hb : 0 < -0.315 + 1.98*ξ + endpointBoost ξ / 8 := by
    refine boost_bound hx (by norm_num) ?_
    have hsq := sq_nonneg (1584 * ξ - 97)
    ring_nf at hsq ⊢
    linarith only [hsq]
  have htotal :
      0 < (5/6)*(1+ξ) - (70/61)*(1-ξ) + endpointBoost ξ / 8 :=
    lt_of_lt_of_le hb (add_le_add hlinear le_rfl)
  have hrt : r*T = e*(1-ξ) + 0.26*T := by
    rw [sub_mul] at ht
    exact sub_eq_iff_eq_add.mp ht
  calc
    0 < e * ((5/6)*(1+ξ) - (70/61)*(1-ξ) + endpointBoost ξ / 8) :=
      mul_pos he htotal
    _ = (5/6)*(e*(1+ξ)) - (70/61)*(e*(1-ξ)) + endpointBoost ξ*e/8 := by
      ring
    _ ≤ (1-e/2)*(e*(1+ξ)) - (0.25+(1-e/2)*0.26)*T +
        endpointBoost ξ*e/8 :=
      add_le_add (sub_le_sub hmain hloss) le_rfl
    _ = 2-e-0.25*T - (1-e/2)*(2*r+r*T) + endpointBoost ξ*e/8 := by
      rw [hrt, show r = 1-e by linarith only [her]]
      ring
    _ ≤ Y-(1-e/2)*L+endpointBoost ξ*e/8 :=
      add_le_add (sub_le_sub hy (mul_le_mul_of_nonneg_left hl hc0)) le_rfl

end NearCube
