-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {f g : Word m → Fin m}

def pairBits (k : ℕ) := (k-3)/2

theorem pair_scale (hh : 14 ≤ q) : 512*(2*q+4) ≤ 2^q := by
  induction q,hh using Nat.le_induction with
  | base => norm_num
  | succ q h ih => rw [pow_succ]; omega

theorem pair_budget (hk : 31 ≤ k) (hm : m = 3*k) (hq : q = pairBits k)
    (ha : 7 * 2^q ≤ 20 * a) :
    ((m:ℝ)*(6/5)) * (m*m:ℝ) ≤ a * (q*q:ℝ) := by
  unfold pairBits at hq
  have hl : (7:ℝ) * m ≤ 48*q := by exact_mod_cast (show 7*m ≤ 48*q by omega)
  have hc := pair_scale (show 14 ≤ q by omega)
  have ht : (3584:ℝ) * m ≤ 60*a := by exact_mod_cast (show 3584*m ≤ 60*a by omega)
  have h1 : (7*(m:ℝ))^2 ≤ (48*(q:ℝ))^2 := pow_le_pow_left₀ (by positivity) hl _
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) a)
  have h3 := mul_le_mul_of_nonneg_right ht (sq_nonneg (m:ℝ))
  linarith only [h2,h3,pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3]

theorem face_cover_bound (hm : 0 < m) :
    (3:ℝ)^m < Real.exp ((m:ℝ)*(6/5)) := by
  have ht : (3:ℝ) < Real.exp (6/5) := by
    rw [show (6:ℝ)/5 = 1+1/5 by norm_num,Real.exp_add]
    have h1 : (5:ℝ)/2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 := Real.add_one_le_exp (1/5)
    nlinarith
  rw [Real.exp_nat_mul]
  exact pow_lt_pow_left₀ ht (by norm_num) hm.ne'

end NearCube
