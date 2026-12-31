-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshBounds

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

def meshBelow (t : ℝ) (Y : Fin m → Mesh N) (T : ℝ) :=
  ∑ V, if meshCost Y V ≤ T then tiltMass t Y V else 0

theorem large_tilt (hb : 0 < b) :
    ∃ L : ℝ, 0 < L ∧ Real.exp (-L*b) ≤ tiltZ L / 2 := by
  let L := 1 + 32 / b^2
  have hp : 0 < L := by unfold L; positivity
  have hh : 32 ≤ L * b^2 := by
    unfold L
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    nlinarith
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hl : 4 * (1+L) ≤ Real.exp (L*b) := by
    have h := Real.add_one_le_exp (L*b/2)
    have h1 := pow_le_pow_left₀ (by positivity) h 2
    rw [sq (Real.exp _),← Real.exp_add,add_halves] at h1
    nlinarith [mul_le_mul_of_nonneg_left hh hp.le]
  refine ⟨L,hp,?_⟩
  have hden := mesh_den hp.le
  rw [neg_mul,Real.exp_neg,← one_div,le_div_iff₀ (by norm_num : (0:ℝ) < 2),tiltZ,
    div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hden (Real.exp_pos (L*b)).le]

end NearCube
