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

theorem target_mass (hm : 0 < m) (ht : 0 ≤ t) {Y V : Fin m → Mesh m}
    (hv : meshValid Y V) (hcost : meshCost Y V ≤ a*m+2) :
    Real.exp (-t*(a*m+3)) * baseMass t V ≤ tiltZ t ^ m * tiltMass t Y V := by
  apply le_trans _ (product_lower hm ht hv)
  apply mul_le_mul_of_nonneg_right _ (base_mass_nonneg ht _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht)
  rw [div_self (by positivity : (m:ℝ) ≠ 0)]
  linarith

theorem cover_mass {ι : Type} [Fintype ι] (hm : 0 < m) (ht : 0 ≤ t)
    (Y : ι → Fin m → Mesh m)
    (hh : ∀ V, ∃ i, meshValid (Y i) V ∧ meshCost (Y i) V ≤ a*m+2) :
    Real.exp (-t*(a*m+3)) ≤ (Fintype.card ι : ℝ) * tiltZ t ^ m := by
  have hp := mesh_pos ht
  have hu (V : Fin m → Mesh m) :
      Real.exp (-t*(a*m+3)) * baseMass t V ≤ ∑ i, tiltZ t ^ m * tiltMass t (Y i) V := by
    obtain ⟨i,h1,h2⟩ := hh V
    exact (target_mass hm ht h1 h2).trans
      (Finset.single_le_sum (f := fun l => tiltZ t ^ m * tiltMass t (Y l) V)
        (fun l _ => mul_nonneg (by positivity) (tilt_mass_nonneg ht _ _)) (Finset.mem_univ i))
  have h := Finset.sum_le_sum (s := Finset.univ) fun V _ => hu V
  rw [← Finset.mul_sum,base_mass_total hm ht,mul_one,Finset.sum_comm] at h
  simpa [← Finset.mul_sum,tilt_mass_total hm ht] using h

end NearCube
