-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ColorCount

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

theorem ratio_control {Q R δ : ℝ} (hR : 3 ≤ R) (hQ : 0 < Q)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (hl : 1-δ < R/Q) (hu : R/Q < 1+δ) :
    1-4*δ < ((Q-1)/(R-1))/(R/Q) ∧ ((Q-1)/(R-1))/(R/Q) < 1+4*δ := by
  have hp : 0 < R-1 := by linarith
  have ht : 0 < R/Q := by linarith
  have h1 := (lt_div_iff₀ hQ).mp hl
  have h2 := (div_lt_iff₀ hQ).mp hu
  have h3 : Q ≤ 2*(R-1) := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hd.le
  have ha : 1-2*δ < (Q-1)/(R-1) := (lt_div_iff₀ hp).mpr (by nlinarith)
  have hb : (Q-1)/(R-1) < 1+2*δ := (div_lt_iff₀ hp).mpr (by nlinarith)
  refine ⟨(lt_div_iff₀ ht).mpr (lt_of_le_of_lt ?_ ha),
    (div_lt_iff₀ ht).mpr (lt_of_lt_of_le hb ?_)⟩
  · nlinarith [mul_le_mul_of_nonneg_left hu.le (show 0 ≤ 1-4*δ by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hl.le (show 0 ≤ 1+4*δ by linarith)]

def colorStep (s b : ℕ) : ℝ := (3:ℝ)^b / 2^s

theorem near_density {δ : ℝ} (hb : 0 < b) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hl : 1-δ < colorStep s b) (hu : colorStep s b < 1+δ) :
    1-4*δ < blockRatio s b / colorStep s b ∧ blockRatio s b / colorStep s b < 1+4*δ := by
  have h3 : (3:ℝ) ≤ 3^b := le_self_pow₀ (by norm_num) hb.ne'
  exact ratio_control h3 (by positivity : (0:ℝ) < 2^s) hd hd' hl hu

end NearCube
