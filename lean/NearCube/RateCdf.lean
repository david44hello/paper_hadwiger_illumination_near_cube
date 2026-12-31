-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateLarge

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {T : ℝ}

theorem mesh_cdf_continuous (Y : Fin m → Mesh N) (T : ℝ) :
    ContinuousOn (fun t => meshBelow t Y T) (Ici 0) := by
  apply continuousOn_finsetSum
  intro V _
  split
  · apply continuousOn_finsetProd
    exact fun i _ => mesh_tilt_continuous _ _
  exact continuousOn_const

theorem mesh_cdf_large (hm : 0 < m) (hN : 0 < N) (hL : 0 < L)
    (hp : Real.exp (-L*b) ≤ tiltZ L / 2) (hT : b*m+m/N ≤ T) (Y : Fin m → Mesh N) :
    1/2 ≤ meshBelow L Y T := by
  have hz := mesh_pos hL.le
  have hh : Real.exp (-L*b)^m ≤ tiltZ L^m * (1/2) := by
    apply (pow_le_pow_left₀ (Real.exp_pos _).le hp m).trans
    rw [show tiltZ L / 2 = tiltZ L * (1/2) by ring,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (by norm_num) (by norm_num) hm.ne') (by positivity)
  let R := fun V => if meshCost Y V ≤ T then 0 else tiltMass L Y V
  have hu (V) : tiltZ L^m * R V ≤ tiltZ L^m * (1/2) * baseMass L V := by
    have hb := base_mass_nonneg hL.le V
    unfold R
    split
    · rw [mul_zero]; positivity
    rename_i h
    apply (product_upper hN hL.le Y V).trans
    apply mul_le_mul_of_nonneg_right _ hb
    apply le_trans _ hh
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (show b*m ≤ meshCost Y V - m/N by linarith) hL.le]
  have h := Finset.sum_le_sum (s := Finset.univ) fun V _ => hu V
  rw [← Finset.mul_sum,← Finset.mul_sum,base_mass_total hN hL.le,mul_one] at h
  have he : meshBelow L Y T + ∑ V, R V = 1 := by
    rw [meshBelow,← Finset.sum_add_distrib,← tilt_mass_total hN hL.le Y]
    exact Finset.sum_congr rfl fun V _ => by unfold R; split <;> simp
  linarith [(mul_le_mul_iff_right₀ (pow_pos hz m)).mp h]

end NearCube
