-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshError
public import NearCube.MeshDecay
public import NearCube.MeshTotal

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

theorem raw_comparison (hN : 0 < N) (ht : 0 ≤ t) (h : meshAllows y v) :
    Real.exp (-t * (cellError y v + 1/N)) * rawBase t v ≤ rawTilt t y v ∧
    rawTilt t y v ≤ Real.exp (-t * (cellError y v - 1/N)) * rawBase t v := by
  unfold rawBase rawTilt
  rw [ite_eq_left h]
  by_cases hv : v.2.val = N
  · rw [ite_eq_left hv,ite_eq_left hv,mul_one,mul_one,mesh_atom hN h hv,decay]
    have hi : (0:ℝ) ≤ 1/N := by positivity
    constructor <;> apply Real.exp_le_exp.mpr <;>
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht) <;> linarith
  rw [ite_eq_right hv,ite_eq_right hv]
  obtain ⟨h1,h2⟩ := mesh_cell (y := y) hN hv
  obtain ⟨h3,h4⟩ := decay_comparison ht h1 h2
  obtain ⟨h5,h6⟩ := cell_comparison t N (meshIndex y v)
  exact ⟨(mul_le_mul_of_nonneg_right h3 (by positivity)).trans h5,
    h6.trans (mul_le_mul_of_nonneg_right h4 (by positivity))⟩

theorem tilt_mass_identity (ht : 0 ≤ t) (y v : Mesh N) :
    tiltZ t * meshTilt t y v = rawTilt t y v / (2*(1+t)) := by
  have hp := lt_of_lt_of_le zero_lt_one (mesh_den ht)
  unfold tiltZ meshTilt
  field_simp

theorem tilt_mass_lower (hN : 0 < N) (ht : 0 ≤ t) (h : meshAllows y v) :
    Real.exp (-t * (cellError y v + 1/N)) * meshBase t v ≤ tiltZ t * meshTilt t y v := by
  rw [tilt_mass_identity ht,meshBase,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (raw_comparison hN ht h).1 (by positivity)

theorem tilt_mass_upper (hN : 0 < N) (ht : 0 ≤ t) (y v : Mesh N) :
    tiltZ t * meshTilt t y v ≤ Real.exp (-t * (cellError y v - 1/N)) * meshBase t v := by
  by_cases h : meshAllows y v
  · rw [tilt_mass_identity ht,meshBase,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (raw_comparison hN ht h).2 (by positivity)
  rw [tilt_mass_identity ht,rawTilt,ite_eq_right h,zero_div]
  exact mul_nonneg (Real.exp_pos _).le (mesh_base_nonneg ht v)

theorem tilt_allows (h : 0 < meshTilt t y v) : meshAllows y v := by
  by_contra hn
  simp [meshTilt,rawTilt,hn] at h

end NearCube
