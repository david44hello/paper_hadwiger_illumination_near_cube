-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshGain
public import NearCube.RateCdf
public import NearCube.ArrayMean

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {T : ℝ}

theorem mesh_gain_bound (hN : 0 < N) (ht : 0 ≤ t) (Y : Fin m → Mesh N) (T : ℝ) :
    meshBelow t Y T * (signCost Y - T) ≤ m*(2*t) := by
  let g := fun i => meshGain (Y i)
  let P := fun i => meshTilt t (Y i)
  rw [meshBelow,Finset.sum_mul]
  calc
    _ ≤ ∑ V, arrayMass P V * arrayCost g V := by
      refine Finset.sum_le_sum fun V _ => ?_
      have hp := tilt_mass_nonneg ht Y V
      change _ ≤ tiltMass t Y V * (∑ i, meshGain (Y i) (V i))
      split
      · rename_i he
        exact mul_le_mul_of_nonneg_left ((sub_le_sub_left he _).trans (sign_gain hN Y V)) hp
      rw [zero_mul]
      exact mul_nonneg hp (Finset.sum_nonneg (fun i _ => by unfold meshGain; split <;> norm_num))
    _ ≤ _ := by
      rw [array_mean (P := P) (fun i => mesh_tilt_sum hN ht (Y i))]
      simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => cell_gain_bound hN ht (Y i))

theorem mesh_median (hm : 0 < m) (hN : 0 < N) (hL : 0 < L)
    (hp : Real.exp (-L*b) ≤ tiltZ L / 2) (hT : b*m+m/N ≤ T)
    (hY : T < signCost Y) :
    ∃ t ∈ Icc (0:ℝ) L, meshBelow t Y T = 1/2 ∧ signCost Y - T ≤ 4*t*m := by
  have h0 : meshBelow 0 Y T ≤ 1/2 := by
    have hh := mesh_gain_bound hN (le_refl 0) Y T
    rw [mul_zero,mul_zero] at hh
    exact (nonpos_of_mul_nonpos_left hh (by linarith)).trans (by norm_num)
  have h1 := mesh_cdf_large hm hN hL hp hT Y
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hL.le
    ((mesh_cdf_continuous Y T).mono Icc_subset_Ici_self)
    (show (1/2:ℝ) ∈ Icc (meshBelow 0 Y T) (meshBelow L Y T) from ⟨h0,h1⟩)
  refine ⟨t,ht,he,?_⟩
  have hh := mesh_gain_bound hN ht.1 Y T
  change meshBelow t Y T = 1/2 at he
  rw [he] at hh
  linarith

end NearCube
