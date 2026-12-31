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

theorem residual_scale (hr : 2/3 ≤ r) (hr' : r < 1)
    (ha : 0 ≤ A) (ha' : A < 2*(1-r)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ∀ b : ℝ, r ≤ b → b ≤ 2-r →
        0 < (1-t)*b ∧ (1-t)*b < r ∧
        (1-r)*b < b - t*(b-A) ∧ b - t*(b-A) < r := by
  have hr0 : 0 < r := by linarith
  have hden : 0 < 2-r-A := by linarith
  have hgap : 0 < 2*(1-r)-A := by linarith
  let δ : ℝ := (9/10) * (2*(1-r)-A) / (2-r-A)
  have hδ : 0 < δ := by
    unfold δ
    exact div_pos (mul_pos (by norm_num) hgap) hden
  have hδ1 : δ < 1 := by
    unfold δ
    rw [div_lt_iff₀ hden]
    linarith
  have heq : δ * (2-r-A) = (9/10) * (2*(1-r)-A) := by
    unfold δ
    exact div_mul_cancel₀ _ hden.ne'
  have hupper : δ * (2-r) + (1-δ)*A < r := by
    nlinarith only [heq, ha', hr]
  have hlower : (1-r)*(2-r) < δ * (2-r) + (1-δ)*A := by
    have h := mul_lt_mul_of_pos_left
      (show 2-r < (9:ℝ)/5 by linarith) (sub_pos.mpr hr')
    nlinarith only [heq, h, ha]
  refine ⟨1-δ, sub_pos.mpr hδ1, by linarith, ?_⟩
  intro b hb hb'
  have hb0 : 0 < b := lt_of_lt_of_le hr0 hb
  have hA : 0 ≤ (1-δ)*A := mul_nonneg (sub_pos.mpr hδ1).le ha
  have hsmall : δ*b + (1-δ)*A < r := by
    linarith only [hupper, mul_le_mul_of_nonneg_left hb' hδ.le]
  have hlarge : (1-r)*b < δ*b + (1-δ)*A := by
    by_contra! h
    have h₁ := mul_lt_mul_of_pos_right hlower hb0
    have h₂ := mul_le_mul_of_nonneg_right hb' hA
    have h₃ := mul_le_mul_of_nonneg_right h (show 0 ≤ 2-r by linarith)
    nlinarith only [h₁, h₂, h₃]
  rw [show 1-(1-δ) = δ by ring,
      show b - (1-δ)*(b-A) = δ*b + (1-δ)*A by ring]
  exact ⟨mul_pos hδ hb0, by linarith only [hsmall, hA], hlarge, hsmall⟩

end NearCube
