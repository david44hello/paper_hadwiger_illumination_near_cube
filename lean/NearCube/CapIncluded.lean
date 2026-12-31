-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.WeightGrow

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r s k j : ℕ} {p : ℝ}

theorem cap_included (hs : s ≤ k) (hk : k ≤ n) :
    (n:ℝ)^s * (n-s).choose (k-s) ≤ (k:ℝ)^s * n.choose k := by
  induction s with
  | zero => simp
  | succ s ih =>
    specialize ih (by omega)
    have hne : 0 < n-s := by omega
    have he : (n-s)*(n-(s+1)).choose (k-(s+1)) = (n-s).choose (k-s) * (k-s) := by
      simpa only [show n-(s+1)+1 = n-s by omega,show k-(s+1)+1 = k-s by omega] using
        Nat.add_one_mul_choose_eq (n-(s+1)) (k-(s+1))
    have hh : (n:ℝ) * (n-(s+1)).choose (k-(s+1)) ≤ (k:ℝ) * (n-s).choose (k-s) := by
      have hc : (n:ℝ) * ((k-s:ℕ):ℝ) ≤ (k:ℝ) * ((n-s:ℕ):ℝ) := by
        rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
        linarith only [mul_le_mul_of_nonneg_right
          (show (k:ℝ) ≤ n by exact_mod_cast hk) (Nat.cast_nonneg (α := ℝ) s)]
      have he' : ((n-s:ℕ):ℝ)*(n-(s+1)).choose (k-(s+1)) =
          ((n-s).choose (k-s):ℝ)*(k-s:ℕ) := by exact_mod_cast he
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n-s:ℕ) by positivity)
      linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg ((n-s).choose (k-s))),
        congrArg (fun x : ℝ => n*x) he']
    rw [pow_succ,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ)^s by positivity),
      mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg k)]

end NearCube
