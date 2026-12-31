-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshFair
public import NearCube.MeshSide

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

def sideMean (t : ℝ) (y : Mesh N) := ∑ p, fairSide t y p * meshSign p

theorem fair_side_nonneg (ht : 0 ≤ t) (y : Mesh N) (p : Bool) : 0 ≤ fairSide t y p :=
  Finset.sum_nonneg (fun _ _ => fair_tilt_nonneg ht _ _)

theorem fair_side_sum (hN : 0 < N) (ht : 0 ≤ t) (y : Mesh N) (p : Bool) :
    fairSide t y p + fairSide t y (!p) = 1 :=
  (mesh_bool_sum (fairTilt t y) p).symm.trans (fair_tilt_sum hN ht y)

theorem fair_side_one (hN : 0 < N) (ht : 0 ≤ t) (y : Mesh N) :
    ∑ p, fairSide t y p = 1 := by rw [Fintype.sum_bool]; exact fair_side_sum hN ht y true

theorem fair_side_eq (hy : y.2.val ≠ 0) (t : ℝ) (p : Bool) :
    fairSide t y p = sideWeight t y p := by
  simp [fairSide,sideWeight,fairTilt,hy]

theorem fair_side_zero (hN : 0 < N) (ht : 0 ≤ t) (hy : y.2.val = 0) (p : Bool) :
    fairSide t y p = 1/2 := by
  have hh : fairSide t y y.1 = 1/2 := by
    simp only [fairSide,fairTilt,hy,ite_true,← Finset.sum_div,Finset.sum_add_distrib]
    change (sideWeight t y y.1 + sideWeight t (meshReverse y) y.1)/2 = 1/2
    have he := side_false hN t (meshReverse y)
    rw [show (!(meshReverse y).1) = y.1 by simp [meshReverse]] at he
    rw [he,side_true hN ht,show meshLevel (meshReverse y) = meshLevel y by rfl]
    ring
  by_cases he : y.1 = p
  · exact he ▸ hh
  have he' : (!y.1) = p := by cases h : y.1 <;> cases p <;> simp [h] at he ⊢
  rw [← he']
  linarith [fair_side_sum hN ht y y.1]

theorem side_mean_bound (hN : 0 < N) (ht : 0 ≤ t) (y : Mesh N) :
    |sideMean t y| ≤ 1 := by
  rw [sideMean]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul,mesh_sign_abs,mul_one, abs_of_nonneg (fair_side_nonneg ht _ _)]
  exact (fair_side_one hN ht y).le

theorem side_mean_zero (hN : 0 < N) (ht : 0 ≤ t) (hy : y.2.val = 0) :
    sideMean t y = 0 := by
  norm_num [sideMean,Fintype.sum_bool,fair_side_zero hN ht hy,meshSign]

theorem side_mean_eq (hN : 0 < N) (ht : 0 ≤ t) (hy : y.2.val ≠ 0) :
    sideMean t y = meshSign y.1 * (1 - 2*mismatch t (meshLevel y)) := by
  have h : sideMean t y = fairSide t y y.1 * meshSign y.1 +
      fairSide t y (!y.1) * meshSign (!y.1) := by
    rw [sideMean,Fintype.sum_bool]
    cases y.1 <;> simp [add_comm]
  have he : meshSign (!y.1) = -meshSign y.1 := by cases y.1 <;> norm_num [meshSign]
  rw [h,he,fair_side_eq hy,fair_side_eq hy,side_true hN ht,side_false hN]
  ring

end NearCube
