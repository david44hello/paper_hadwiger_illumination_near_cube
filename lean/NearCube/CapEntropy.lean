-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CapZero
public import NearCube.LocalData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {p : ℝ}

set_option exponentiation.threshold 1200 in
theorem cap_entropy (hn : 0 < n) (hp : 0 < p) (hp' : p ≤ (1-1/Real.sqrt 2)/2) :
    (capCount n p:ℝ) ≤ (2:ℝ)^((605/1000:ℝ)*n) := by
  let r := ⌈(n:ℝ)*p⌉₊ - 1
  have hr : (r:ℝ) < n*p := by
    rw [← Nat.lt_ceil]
    have hc : 0 < ⌈(n:ℝ)*p⌉₊ := by rw [Nat.lt_ceil,Nat.cast_zero]; positivity
    unfold r; omega
  have hr' : 1000*r ≤ 147*n := by
    have hu : p ≤ (147:ℝ)/1000 := by linarith [root_interval.1]
    have h : 1000*(r:ℝ) ≤ 147*n := by
      linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ (n:ℝ) by positivity)]
    exact_mod_cast h
  have hb : capCount n p * 6^(n-r) ≤ 7^n := by
    apply le_trans (Nat.mul_le_mul_right _ (cap_count_uniform_upper hn hp))
    change (∑ i ∈ Finset.range (r+1), n.choose i) * 6^(n-r) ≤ _
    rw [Finset.sum_mul]
    have hsub : Finset.range (r+1) ⊆ Finset.range (n+1) := Finset.range_mono (by omega)
    calc
      _ ≤ ∑ i ∈ Finset.range (r+1), 1^i * 6^(n-i) * n.choose i := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [one_pow,one_mul,Nat.mul_comm _ (6^(n-r))]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by
          have := Finset.mem_range.mp hi; omega))
      _ ≤ ∑ i ∈ Finset.range (n+1), 1^i * 6^(n-i) * n.choose i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = 7^n := by simpa only [Nat.cast_id] using (add_pow (1:ℕ) 6 n).symm
  have h0 : (7:ℕ)^1000 ≤ 2^605 * 6^853 := by norm_num
  have hf : (capCount n p)^1000 ≤ 2^(605*n) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (6:ℕ)^((n-r)*1000) by positivity)
    calc
      _ = (capCount n p * 6^(n-r))^1000 := by rw [mul_pow,pow_mul]
      _ ≤ (7^n)^1000 := Nat.pow_le_pow_left hb _
      _ = (7^1000)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm n]
      _ ≤ (2^605 * 6^853)^n := Nat.pow_le_pow_left h0 n
      _ ≤ _ := by
        rw [mul_pow,← pow_mul,← pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  apply le_of_pow_le_pow_left₀ (show 1000 ≠ (0:ℕ) by decide) (by positivity)
  rw [← Real.rpow_mul_natCast,show (605/1000:ℝ)*n*(1000:ℕ) = ((605*n:ℕ):ℝ) by push_cast; ring,
    Real.rpow_natCast]
  · exact_mod_cast hf
  · norm_num

end NearCube
