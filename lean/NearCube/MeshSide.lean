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

def sideWeight (t : ℝ) (y : Mesh N) (p : Bool) := ∑ i, meshTilt t y (p,i)

def mismatch (t a : ℝ) :=
  (Real.exp (-t*a) - Real.exp (-t)) / (2 - Real.exp (-t))

theorem side_sum (hN : 0 < N) (ht : 0 ≤ t) (y : Mesh N) (p : Bool) :
    sideWeight t y p + sideWeight t y (!p) = 1 :=
  (mesh_bool_sum (meshTilt t y) p).symm.trans (mesh_tilt_sum hN ht y)

theorem side_false (hN : 0 < N) (t : ℝ) (y : Mesh N) :
    sideWeight t y (!y.1) = mismatch t (meshLevel y) := by
  unfold sideWeight meshTilt
  rw [← Finset.sum_div,raw_mismatch,decay_last hN]
  rfl

theorem side_true (hN : 0 < N) (ht : 0 ≤ t) (y : Mesh N) :
    sideWeight t y y.1 = 1 - mismatch t (meshLevel y) := by
  rw [← side_false hN]
  linarith [side_sum hN ht y y.1]

theorem mismatch_chord (ht : 0 ≤ t) (ha : a ∈ Icc (0:ℝ) 1) :
    a + Real.exp (-t) / 2 * (1-a) ≤ 1 - 2*mismatch t a := by
  have he := convexOn_exp.2 (mem_univ (-t)) (mem_univ (0:ℝ)) ha.1
    (sub_nonneg.mpr ha.2) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one,mul_comm a (-t)] at he
  have hp := zero_lt_one.trans_le (mesh_den ht)
  have hx := Real.exp_pos (-t)
  have hl : 0 ≤ Real.exp (-t)^2 * (1-a) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ha.2)
  unfold mismatch
  rw [le_sub_comm,← mul_div_assoc,div_le_iff₀ hp]
  linarith

theorem mismatch_lower (hl : 0 < l) (ht : l ≤ t) (hL : t ≤ L)
    (ha : a ≤ 1-r) (hr : 0 < r) :
    Real.exp (-L) * (l*r) / 2 ≤ mismatch t a := by
  have hd := mesh_den (hl.le.trans ht)
  have hh : -L ≤ -t := neg_le_neg hL
  have he : -t + l*r ≤ -t*a := by
    nlinarith [mul_le_mul_of_nonneg_left ha (hl.le.trans ht)]
  have hf := Real.exp_le_exp.mpr he
  rw [Real.exp_add] at hf
  have hb : Real.exp (-L)*(l*r) ≤ Real.exp (-t*a) - Real.exp (-t) := by
    calc
      _ ≤ Real.exp (-t)*(l*r) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh) (by positivity)
      _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (l*r)) (Real.exp_pos (-t)).le]
  unfold mismatch
  rw [div_le_div_iff₀ (by norm_num) (zero_lt_one.trans_le hd)]
  have hh' : 0 ≤ Real.exp (-L) * (l*r) := by positivity
  linarith [mul_nonneg hh' (Real.exp_pos (-t)).le]

end NearCube
