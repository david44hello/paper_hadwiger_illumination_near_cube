-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

/-- A sign and an index. For a target the index counts mesh steps from
zero. For a draw the final index is an atom, and the others are cells. -/
abbrev Mesh (N : ℕ) := Bool × Fin (N+1)

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

def meshSign (p : Bool) : ℝ := if p then 1 else -1

def meshLevel (y : Mesh N) : ℝ := (y.2.val:ℝ)/N

def meshValue (y : Mesh N) : ℝ := meshSign y.1 * meshLevel y

def cellLevel (v : Mesh N) : ℝ :=
  if v.2.val = N then 1 else ((v.2.val:ℝ)+1)/N

def cellValue (v : Mesh N) : ℝ := meshSign v.1 * cellLevel v

def cellError (y v : Mesh N) : ℝ := |meshValue y - cellValue v|

def meshAllows (y v : Mesh N) : Prop := y.1 = v.1 ∨ v.2.val < N - y.2.val

def meshIndex (y v : Mesh N) : ℕ :=
  if y.1 = v.1 then
    if v.2.val < y.2.val then y.2.val - (v.2.val+1) else v.2.val - y.2.val
  else y.2.val + v.2.val

def decay (N : ℕ) (t : ℝ) (i : ℕ) : ℝ := Real.exp (-t * (i/N:ℝ))

def rawBase (t : ℝ) (v : Mesh N) := if v.2.val = N then (1:ℝ) else t/N

def rawCell (N : ℕ) (t : ℝ) (i : ℕ) := decay N t i - decay N t (i+1)

def rawTilt (t : ℝ) (y v : Mesh N) :=
  if meshAllows y v then
    if v.2.val = N then decay N t (N-y.2.val) else rawCell N t (meshIndex y v)
  else 0

def meshBase (t : ℝ) (v : Mesh N) := rawBase t v / (2 * (1+t))

def meshTilt (t : ℝ) (y v : Mesh N) := rawTilt t y v / (2 - Real.exp (-t))

theorem mesh_sign_abs (p : Bool) : |meshSign p| = 1 := by cases p <;> norm_num [meshSign]

theorem mesh_den (ht : 0 ≤ t) : 1 ≤ 2 - Real.exp (-t) := by
  have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  linarith

theorem mesh_pos (ht : 0 ≤ t) : 0 < tiltZ t :=
  div_pos (lt_of_lt_of_le zero_lt_one (mesh_den ht)) (by positivity)

theorem mesh_base_nonneg (ht : 0 ≤ t) (v : Mesh N) : 0 ≤ meshBase t v := by
  unfold meshBase rawBase
  split <;> positivity

theorem raw_cell_nonneg (ht : 0 ≤ t) (N i : ℕ) : 0 ≤ rawCell N t i := by
  apply sub_nonneg.mpr
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht)
  gcongr
  omega

theorem mesh_tilt_nonneg (ht : 0 ≤ t) (y v : Mesh N) : 0 ≤ meshTilt t y v := by
  apply div_nonneg _ (le_trans zero_le_one (mesh_den ht))
  unfold rawTilt
  split_ifs
  · exact (Real.exp_pos _).le
  · exact raw_cell_nonneg ht _ _
  exact le_rfl

theorem mesh_tilt_continuous (y v : Mesh N) : ContinuousOn (fun t => meshTilt t y v) (Ici 0) := by
  apply ContinuousOn.div
  · unfold rawTilt rawCell decay
    split_ifs <;> fun_prop
  · fun_prop
  intro t ht
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (mesh_den ht))

end NearCube
