-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EqualData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {H : Finset (Fin m)} {y : Euc m} {b v : Word m}
  {u : Coords m} {a : Word m → Coords m}

theorem bias_rescale (hk : 1 ≤ k) (hy : y ∈ unitCube m) (ε : ℝ) (p : Fin m)
    (hf : 0 ≤ form u (bias p ε v)) :
    0 ≤ form (scaleForm k y u) (bias p ε v) := by
  have hl : 0 ≤ loss u y := by
    unfold loss
    apply Finset.sum_nonneg
    intro i _
    apply sub_nonneg.mpr
    calc
      u i * y i ≤ max (u i) 0 * y i :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hy i).1
      _ ≤ max (u i) 0 :=
        mul_le_of_le_one_right (le_max_right _ _) (hy i).2
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc : 0 ≤ (k : ℝ) / loss u y :=
    div_nonneg (zero_le_one.trans hk') hl
  calc
    0 ≤ ((k : ℝ) / loss u y) * form u (bias p ε v) :=
      mul_nonneg hc hf
    _ = form (scaleForm k y u) (bias p ε v) := by
      rw [scaleForm, form_apply, form_apply, Finset.mul_sum]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

end NearCube
