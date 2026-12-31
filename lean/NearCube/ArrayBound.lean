-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ArrayMean

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {α : Type} [Fintype α] {m : ℕ} {T : ℝ}
  {X Y : Fin m → α} {P e : Fin m → α → ℝ}

variable {s h : ℝ}

theorem single_exp_bound {w f : α → ℝ} (hw : ∀ v, 0 ≤ w v) (hn : ∑ v, w v = 1)
    (hf : ∀ v, 0 < w v → |f v| ≤ 1) (hz : ∑ v, w v * f v = 0) (hs : |s| ≤ 1) :
    (∑ v, w v * Real.exp (s * f v)) ≤ Real.exp (s^2) := by
  calc
    _ ≤ ∑ v, (w v * (s^2 + 1) + s * (w v * f v)) := by
      refine Finset.sum_le_sum fun v _ => ?_
      rcases (hw v).eq_or_lt with hv|hv
      · simp [← hv]
      have hb : |s*f v| ≤ |s| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf v hv)
      have hu := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hb.trans hs))).2
      have hp := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs,sq_abs] at hp
      have he : Real.exp (s*f v) ≤ s^2+1+s*f v := by linarith
      exact (mul_le_mul_of_nonneg_left he hv.le).trans_eq (by ring)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hn,hz,one_mul,mul_zero,add_zero]
      exact Real.add_one_le_exp _

theorem array_exp_bound (hw : ∀ i v, 0 ≤ P i v) (hn : ∀ i, ∑ v, P i v = 1)
    (hf : ∀ i v, 0 < P i v → |e i v| ≤ 1)
    (hz : ∀ i, ∑ v, P i v * e i v = 0) (hs : |s| ≤ 1) :
    (∑ X, arrayMass P X * Real.exp (s * arrayCost e X)) ≤ Real.exp (m*s^2) := by
  rw [array_mgf,Real.exp_natCast_mul]
  refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (hw i v) (Real.exp_pos _).le)
    (fun i _ => single_exp_bound (hw i) (hn i) (hf i) (hz i) hs)).trans_eq ?_
  simp

theorem array_tail (hw : ∀ i v, 0 ≤ P i v) (hn : ∀ i, ∑ v, P i v = 1)
    (hf : ∀ i v, 0 < P i v → |e i v| ≤ 1)
    (hz : ∀ i, ∑ v, P i v * e i v = 0) (hs : |s| ≤ 1) :
    (∑ X, if 2*m*s^2 ≤ s*arrayCost e X then arrayMass P X else 0) ≤
      Real.exp (-(m*s^2)) := by
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (2*m*s^2))).mp
  rw [← Real.exp_add, show -(↑m*s^2)+2*m*s^2 = m*s^2 by ring,Finset.sum_mul]
  refine le_trans ?_ (array_exp_bound hw hn hf hz hs)
  refine Finset.sum_le_sum fun X _ => ?_
  have hp : 0 ≤ arrayMass P X := Finset.prod_nonneg fun i _ => hw _ _
  split
  · rename_i h1
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hp
  rw [zero_mul]
  positivity

end NearCube
