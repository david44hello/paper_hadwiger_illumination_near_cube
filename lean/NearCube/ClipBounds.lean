-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshProduct

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

def clipValue (r : ℝ) (v : Mesh N) := meshSign v.1 * max r (cellLevel v)

def clipped (r : ℝ) (V : Fin m → Mesh N) : Euc m := WithLp.toLp 2 fun i => clipValue r (V i)

theorem clip_abs (v : Mesh N) : |clipValue r v| = max r (cellLevel v) := by
  have he : 0 ≤ cellLevel v := by unfold cellLevel;split <;> positivity
  rw [clipValue,abs_mul,mesh_sign_abs,one_mul,abs_of_nonneg (he.trans (le_max_right _ _))]

theorem clip_ne (hm : 0 < m) (hr : 0 < r) (V : Fin m → Mesh N) :
    clipped r V ≠ 0 := by
  intro h
  let i : Fin m := ⟨0,hm⟩
  have he : 0 < |clipped r V i| := by
    change 0 < |clipValue r (V i)|
    rw [clip_abs]
    exact hr.trans_le (le_max_left _ _)
  simp [h] at he

theorem clip_move (hN : 0 < N) (hr : 0 < r) (hr' : r ≤ 1) (v : Mesh N) :
    |cellValue v - (1-r)*clipValue r v| ≤ 2*r := by
  have hp := cell_level_mem hN v
  have hu : |clipValue r v| ≤ 1 := by rw [clip_abs];exact max_le hr' hp.2
  have h1 : |cellValue v - clipValue r v| ≤ r := by
    rw [cellValue,clipValue,← mul_sub,abs_mul,mesh_sign_abs,one_mul,abs_le]
    rcases max_choice r (cellLevel v) with h|h <;> rw [h] <;>
      constructor <;> linarith [le_max_right r (cellLevel v),hp.1]
  rw [show cellValue v - (1-r)*clipValue r v =
    (cellValue v - clipValue r v) + r*clipValue r v by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hr]
  nlinarith

end NearCube
