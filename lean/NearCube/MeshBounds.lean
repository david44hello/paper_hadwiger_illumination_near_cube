-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshProduct

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

theorem product_lower (hN : 0 < N) (ht : 0 ≤ t) (hv : meshValid Y V) :
    Real.exp (-t * (meshCost Y V + m/N)) * baseMass t V ≤ tiltZ t ^ m * tiltMass t Y V := by
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => mul_nonneg (Real.exp_pos _).le (mesh_base_nonneg ht (V i)))
    (fun i _ => tilt_mass_lower hN ht (hv i))
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← Real.exp_sum,← Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_div_assoc,mul_one] at h
  exact h

theorem product_upper (hN : 0 < N) (ht : 0 ≤ t) (Y V : Fin m → Mesh N) :
    tiltZ t ^ m * tiltMass t Y V ≤ Real.exp (-t * (meshCost Y V - m/N)) * baseMass t V := by
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => mul_nonneg (mesh_pos ht).le (mesh_tilt_nonneg ht (Y i) (V i)))
    (fun i _ => tilt_mass_upper hN ht (Y i) (V i))
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← Real.exp_sum,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_div_assoc,mul_one] at h
  exact h

end NearCube
