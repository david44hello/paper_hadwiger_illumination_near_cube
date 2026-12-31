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

variable {p q : Bool} {r l : ℝ}

def meshReverse (y : Mesh N) : Mesh N := (!y.1,y.2)

def fairTilt (t : ℝ) (y v : Mesh N) :=
  if y.2.val = 0 then (meshTilt t y v + meshTilt t (meshReverse y) v)/2 else meshTilt t y v

def fairSide (t : ℝ) (y : Mesh N) (p : Bool) := ∑ i, fairTilt t y (p,i)

def fairAllows (y v : Mesh N) : Prop := y.2.val = 0 ∨ meshAllows y v

theorem zero_cell (hy : y.2.val = 0) (v : Mesh N) : cellError y v = cellLevel v := by
  have h : meshValue y = 0 := by simp [meshValue,meshLevel,hy]
  rw [cellError,h,zero_sub,abs_neg,cell_abs]

theorem fair_tilt_nonneg (ht : 0 ≤ t) (y v : Mesh N) : 0 ≤ fairTilt t y v := by
  unfold fairTilt
  split
  · exact div_nonneg (add_nonneg (mesh_tilt_nonneg ht _ _) (mesh_tilt_nonneg ht _ _)) (by norm_num)
  exact mesh_tilt_nonneg ht _ _

theorem fair_tilt_sum (hN : 0 < N) (ht : 0 ≤ t) (y : Mesh N) :
    ∑ v, fairTilt t y v = 1 := by
  by_cases h : y.2.val = 0
  · simp only [fairTilt,ite_eq_left h,← Finset.sum_div,Finset.sum_add_distrib,mesh_tilt_sum hN ht]
    norm_num
  simp only [fairTilt,ite_eq_right h,mesh_tilt_sum hN ht]

theorem fair_tilt_upper (hN : 0 < N) (ht : 0 ≤ t) (y v : Mesh N) :
    tiltZ t * fairTilt t y v ≤ Real.exp (-t * (cellError y v - 1/N)) * meshBase t v := by
  have hu := tilt_mass_upper hN ht y v
  unfold fairTilt
  split
  · rename_i h
    have hh := tilt_mass_upper hN ht (meshReverse y) v
    rw [zero_cell (y := meshReverse y) h,← zero_cell h] at hh
    linarith
  exact hu

theorem fair_allows (h : 0 < fairTilt t y v) : fairAllows y v := by
  by_cases hy : y.2.val = 0
  · exact Or.inl hy
  rw [fairTilt,ite_eq_right hy] at h
  exact Or.inr (tilt_allows h)

theorem fair_error (hN : 0 < N) (h : fairAllows y v) : cellError y v ≤ 1 := by
  rcases h with h|h
  · rw [zero_cell h]
    exact (cell_level_mem hN _).2
  exact mesh_error_le hN h

theorem fair_continuous (y v : Mesh N) : ContinuousOn (fun t => fairTilt t y v) (Ici 0) := by
  unfold fairTilt
  split
  · exact ((mesh_tilt_continuous _ _).add (mesh_tilt_continuous _ _)).div_const _
  exact mesh_tilt_continuous _ _

end NearCube
