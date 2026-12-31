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

def meshAtom (y : Mesh N) : Mesh N := (y.1,Fin.last N)

def signCost (Y : Fin m → Mesh N) := ∑ i, (1 - meshLevel (Y i))

def meshGain (y v : Mesh N) := if v = meshAtom y then (0 : ℝ) else 1

theorem atom_cost (hN : 0 < N) (y : Mesh N) :
    cellError y (meshAtom y) = 1 - meshLevel y := by
  rw [cell_same (by rfl),cellLevel,ite_eq_left (by rfl),
    abs_of_nonpos (sub_nonpos.mpr (mesh_level_mem hN y).2),neg_sub]

theorem atom_mass (hN : 0 < N) (ht : 0 ≤ t) (y : Mesh N) :
    1-2*t ≤ meshTilt t y (meshAtom y) := by
  have he : rawTilt t y (meshAtom y) = Real.exp (-t * (1-meshLevel y)) := by
    rw [rawTilt,ite_eq_left (show meshAllows y (meshAtom y) from Or.inl rfl),
      ite_eq_left (by rfl),decay,Nat.cast_sub (by omega),sub_div,
      div_self (by positivity : (N:ℝ) ≠ 0)]
    rfl
  rw [meshTilt,he,le_div_iff₀ (zero_lt_one.trans_le (mesh_den ht))]
  have hu := Real.add_one_le_exp (-t)
  have hd := mesh_den ht
  have ha := (mesh_level_mem hN y).1
  nlinarith [Real.add_one_le_exp (-t*(1-meshLevel y))]

theorem sign_gain (hN : 0 < N) (Y V : Fin m → Mesh N) :
    signCost Y - meshCost Y V ≤ ∑ i, meshGain (Y i) (V i) := by
  rw [signCost,meshCost,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold meshGain
  split
  · rename_i he
    rw [he,atom_cost hN,sub_self]
  have hh := (mesh_level_mem hN (Y i)).1
  have hp : 0 ≤ cellError (Y i) (V i) := abs_nonneg _
  linarith

theorem cell_gain_bound (hN : 0 < N) (ht : 0 ≤ t) (y : Mesh N) :
    ∑ v, meshTilt t y v * meshGain y v ≤ 2*t := by
  have he (v) : meshTilt t y v * meshGain y v =
      meshTilt t y v - (if v = meshAtom y then meshTilt t y v else 0) := by
    unfold meshGain
    split <;> simp
  rw [Finset.sum_congr rfl (fun v _ => he v),Finset.sum_sub_distrib,mesh_tilt_sum hN ht,
    Finset.sum_ite_eq']
  simpa using (show 1 - meshTilt t y (meshAtom y) ≤ 2*t by linarith [atom_mass hN ht y])

end NearCube
