-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.EdgeChoice
public import NearCube.EndpointGain

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma gain_both {e a b u D : ℝ} (he : e ≤ 1/3)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ e) (hu : 0 ≤ u)
    (hg : 0 < D + u*((5/6)*allowance e a b)) :
    0 < D + u*(e-a-(e/2)*b) ∧
    0 < D + u*(e-b-(e/2)*a) := by
  rw [allowance, if_neg (not_lt.mpr hs)] at hg
  have endpoint (x y : ℝ) (hy : 0 ≤ y) (hxy : x+y ≤ e)
      (hm : x ≤ max a b) :
      0 < D + u*(e-x-(e/2)*y) := by
    have hmul : (e/2)*y ≤ (1/6)*(e-x) := by
      exact mul_le_mul (by linarith only [he]) (by linarith only [hxy])
        hy (by norm_num)
    have hc : (5/6)*(e-max a b) ≤ e-x-(e/2)*y := by
      linarith only [hm, hmul]
    exact lt_of_lt_of_le hg
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hu))
  exact ⟨endpoint a b hb hs (le_max_left a b),
    endpoint b a ha (by linarith only [hs]) (le_max_right a b)⟩

theorem finish_gain {e ξ L Y a b : ℝ} (hr : 2/3 ≤ r) (her : r+e = 1) (he : 0 < e)
    (hx : 0 ≤ ξ) (hu : ξ ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ e*(1+ξ))
    (hle : allowance e a b ≤ 0.15*e)
    (hg : e*(0.069+0.59*ξ) < Y+1.5*allowance e a b-(1-e/2)*L) :
    let u := endpointBoost ξ
    Y + u*(2-a-b) > (1-e/2)*(L+2*u) ∨
       (0 < Y - (1-e/2)*L + u*(e-a-(e/2)*b) ∧
        0 < Y - (1-e/2)*L + u*(e-b-(e/2)*a)) := by
  dsimp only
  obtain ⟨hpos, hlarge⟩ := gain_large hx hu
  by_cases hs : e < a+b
  · left
    rw [allowance, if_pos hs] at hg
    have hsum := mul_le_mul_of_nonneg_left hab hpos.le
    have hmargin := mul_pos he hlarge
    linarith only [hg, hsum, hmargin]
  · right
    have he' : e ≤ 1/3 := by linarith only [hr, her]
    apply gain_both he' ha hb (not_lt.mp hs) hpos.le
    have hh : 0 ≤ allowance e a b / e :=
      div_nonneg (allowance_nonneg e a b ha hb) he.le
    have hh' : allowance e a b / e ≤ 0.15 :=
      (div_le_iff₀ he).2 hle
    have hnear := gain_near hx hu hh hh'
    have hscaled := mul_pos hnear he
    rw [add_mul, mul_assoc _ (allowance e a b / e) e,
      div_mul_cancel₀ _ he.ne'] at hscaled
    linarith only [hg, hscaled]

theorem finish_far {e ξ L Y a b T : ℝ} (hr : 2/3 ≤ r) (her : r+e = 1) (he : 0 < e)
    (hx : 0 ≤ ξ) (hu : ξ ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : 0.15*e < allowance e a b)
    (ht : (r-0.26)*T = e*(1-ξ)) (hl : L ≤ 2*r+r*T) (hy : 2-e-0.25*T ≤ Y) :
    let u := endpointBoost ξ
    0 < Y - (1-e/2)*L + u*(e-a-(e/2)*b) ∧
    0 < Y - (1-e/2)*L + u*(e-b-(e/2)*a) := by
  dsimp only
  have hs : a+b ≤ e := by
    apply le_of_not_gt
    intro h
    rw [allowance, if_pos h] at hle
    have hpos : 0 < 0.15*e := mul_pos (by norm_num) he
    exact (not_lt_of_ge hpos.le) hle
  have he' : e ≤ 1/3 := by linarith only [hr, her]
  have hpos := (gain_large hx hu).1
  apply gain_both he' ha hb hs hpos.le
  have hcut : e/8 ≤ (5/6)*allowance e a b := by
    rw [show (0.15 : ℝ) = 3/20 by norm_num] at hle
    linarith only [hle]
  have hfar := gain_far hr he her hx hu ht hl hy
  have hmul := mul_le_mul_of_nonneg_left hcut hpos.le
  linarith only [hfar, hmul]

end NearCube
