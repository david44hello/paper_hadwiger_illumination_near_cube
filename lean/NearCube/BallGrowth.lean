-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem polynomial_volume (n r : ℕ) :
    hammingVolume n r ≤ (r+1) * (n+1)^r := by
  unfold hammingVolume
  calc
    _ ≤ ∑ _j ∈ Finset.range (r+1), (n+1)^r := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      calc
        Nat.choose n j ≤ n ^ j := by apply Nat.choose_le_pow
        _ ≤ (n+1)^j := Nat.pow_le_pow_left (Nat.le_succ n) j
        _ ≤ (n+1)^r := Nat.pow_le_pow_right (Nat.succ_pos n) hj'
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem absorb_volume {a b : ℝ} (hab : a < b) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      2 * (2 : ℝ) ^ (a * n) * hammingVolume n r ≤ (2 : ℝ) ^ (b * n) := by
  let c : ℝ := 2 * ((r : ℝ) + 1) * 2 ^ r
  have hbase : 1 < (2 : ℝ) ^ (b - a) :=
    Real.one_lt_rpow (by norm_num) (sub_pos.mpr hab)
  have hlim :
      Tendsto (fun n : ℕ => (n : ℝ) ^ r / ((2 : ℝ) ^ (b - a)) ^ n)
        atTop (𝓝 0) := by
    apply tendsto_pow_const_div_const_pow_of_one_lt
    exact hbase
  have hscaled :
      Tendsto (fun n : ℕ => c * ((n : ℝ) ^ r / ((2 : ℝ) ^ (b - a)) ^ n))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul c
  have hsmall : ∀ᶠ n : ℕ in atTop,
      c * ((n : ℝ) ^ r / ((2 : ℝ) ^ (b - a)) ^ n) < 1 :=
    hscaled.eventually_lt_const zero_lt_one
  filter_upwards [eventually_ge_atTop (1 : ℕ), hsmall] with n hn h
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hvol :
      (hammingVolume n r : ℝ) ≤ ((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r := by
    exact_mod_cast polynomial_volume n r
  have hden : 0 < ((2 : ℝ) ^ (b - a)) ^ n := by positivity
  rw [← mul_div_assoc, div_lt_iff₀ hden, one_mul] at h
  have hv : 2 * (hammingVolume n r : ℝ) ≤ ((2 : ℝ) ^ (b - a)) ^ n := by
    calc
      _ ≤ 2 * (((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r) :=
        mul_le_mul_of_nonneg_left hvol (by norm_num)
      _ ≤ 2 * (((r : ℝ) + 1) * (2 * (n : ℝ)) ^ r) := by
        gcongr
        linarith
      _ = c * (n : ℝ) ^ r := by
        unfold c
        rw [mul_pow]
        ring
      _ ≤ _ := h.le
  calc
    _ = (2 : ℝ) ^ (a * n) * (2 * (hammingVolume n r : ℝ)) := by ring
    _ ≤ (2 : ℝ) ^ (a * n) * ((2 : ℝ) ^ (b - a)) ^ n :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (2 : ℝ) ^ (b * n) := by
      rw [← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

end NearCube
