-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.WeightGrow

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r s k j : ℕ} {p : ℝ}

theorem cap_larger (hr : 1 ≤ r) (hn : r ≤ n)
    (hp : 0 < p) (he : n * p ≤ (r:ℝ) + 1) (j : ℕ) :
    p^j * (n.choose (r+j):ℝ) ≤ (2:ℝ)^j * n.choose r := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc]
    by_cases hc : r+j < n
    · have h1 : (n.choose (r+j+1):ℝ) * ((r+j:ℕ)+1:ℝ) =
          (n.choose (r+j):ℝ) * (n-(r+j):ℕ) := by
        exact_mod_cast cap_choose_step n (r+j) hc
      have h2 : p*(n.choose (r+j+1):ℝ) ≤ 2*n.choose (r+j) := by
        apply le_of_mul_le_mul_right _ (show 0 < ((r+j:ℕ)+1:ℝ) by positivity)
        rw [mul_assoc,h1,← mul_assoc,mul_comm p,mul_assoc, mul_comm (2:ℝ),mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_comm p]
        have h3 : ((n-(r+j):ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
        push_cast
        linarith [mul_le_mul_of_nonneg_right h3 hp.le,Nat.cast_nonneg (α := ℝ) j,
          Nat.cast_nonneg (α := ℝ) r]
      rw [pow_succ,pow_succ,mul_assoc]
      linarith only [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ p^j by positivity),ih]
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < r+j+1),Nat.cast_zero,mul_zero]
      positivity

end NearCube
