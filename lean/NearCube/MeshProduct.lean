-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshCompare

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

def cellPoint (V : Fin m → Mesh N) : Euc m := WithLp.toLp 2 fun i => cellValue (V i)

def meshPoint (Y : Fin m → Mesh N) : Euc m := WithLp.toLp 2 fun i => meshValue (Y i)

def meshCost (Y V : Fin m → Mesh N) := ∑ i, cellError (Y i) (V i)

def meshValid (Y V : Fin m → Mesh N) : Prop := ∀ i, meshAllows (Y i) (V i)

def baseMass (t : ℝ) (V : Fin m → Mesh N) := ∏ i, meshBase t (V i)

def tiltMass (t : ℝ) (Y V : Fin m → Mesh N) := ∏ i, meshTilt t (Y i) (V i)

theorem cell_point_cube (hN : 0 < N) (V : Fin m → Mesh N) : cellPoint V ∈ Q m := by
  intro i
  change |cellValue (V i) - 0| ≤ 1
  rw [sub_zero,cell_abs]
  exact (cell_level_mem hN _).2

theorem cell_point_ne (hm : 0 < m) (hN : 0 < N) (V : Fin m → Mesh N) : cellPoint V ≠ 0 := by
  intro he
  let i : Fin m := ⟨0,hm⟩
  have h : 0 < |cellPoint V i| := by
    change 0 < |cellValue (V i)|
    rw [cell_abs]
    exact (cell_level_mem hN _).1
  simp [he] at h

theorem base_mass_nonneg (ht : 0 ≤ t) (V : Fin m → Mesh N) : 0 ≤ baseMass t V :=
  Finset.prod_nonneg fun _ _ => mesh_base_nonneg ht _

theorem tilt_mass_nonneg (ht : 0 ≤ t) (Y V : Fin m → Mesh N) : 0 ≤ tiltMass t Y V :=
  Finset.prod_nonneg fun _ _ => mesh_tilt_nonneg ht _ _

theorem base_mass_total (hN : 0 < N) (ht : 0 ≤ t) (m : ℕ) :
    (∑ V : Fin m → Mesh N, baseMass t V) = 1 := by
  change (∑ V : Fin m → Mesh N, ∏ i, (fun (_ : Fin m) v => meshBase t v) i (V i)) = 1
  rw [← Fintype.prod_sum (fun (_ : Fin m) (v : Mesh N) => meshBase t v)]
  simp [mesh_base_sum hN ht]

theorem tilt_mass_total (hN : 0 < N) (ht : 0 ≤ t) (Y : Fin m → Mesh N) :
    (∑ V, tiltMass t Y V) = 1 := by
  unfold tiltMass
  rw [← Fintype.prod_sum (fun i v => meshTilt t (Y i) v)]
  simp [mesh_tilt_sum hN ht]

theorem tilt_valid (ht : 0 ≤ t) (hh : 0 < tiltMass t Y V) : meshValid Y V := by
  intro i
  apply tilt_allows
  apply lt_of_le_of_ne (mesh_tilt_nonneg ht _ _)
  exact fun he => hh.ne' (Finset.prod_eq_zero (Finset.mem_univ i) he.symm)

end NearCube
