-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

theorem cell_comparison (t : ℝ) (N i : ℕ) :
    decay N t (i+1) * (t/N) ≤ rawCell N t i ∧
      rawCell N t i ≤ decay N t i * (t/N) := by
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t/N)) (Real.exp_pos (-t * (((i+1:ℕ):ℝ)/N))).le
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(t/N))) (Real.exp_pos (-t * (i/N:ℝ))).le
  rw [← Real.exp_add,show -t * (((i+1:ℕ):ℝ)/N) + t/N = -t * (i/N:ℝ) by push_cast; ring] at h1
  rw [← Real.exp_add,show -t * (i/N:ℝ) + -(t/N) = -t * (((i+1:ℕ):ℝ)/N) by push_cast; ring] at h2
  unfold rawCell decay
  constructor <;> linarith

theorem decay_comparison (ht : 0 ≤ t) (h : (i:ℝ)/N ≤ a) (h' : a ≤ ((i:ℝ)+1)/N) :
    Real.exp (-t * (a + 1/N)) ≤ decay N t (i+1) ∧
    decay N t i ≤ Real.exp (-t * (a - 1/N)) := by
  unfold decay
  rw [Nat.cast_add,Nat.cast_one,add_div]
  rw [add_div] at h'
  constructor <;> apply Real.exp_le_exp.mpr <;>
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht) <;> linarith

end NearCube
