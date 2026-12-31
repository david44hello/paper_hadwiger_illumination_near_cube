-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

lemma cap_choose_step (m i : ℕ) (hi : i < m) :
    m.choose (i+1) * (i+1) = m.choose i * (m-i) := by
  have hp : 0 < i.factorial * (m-(i+1)).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hf : (m-i).factorial = (m-i) * (m-(i+1)).factorial := by
    rw [show m-i = m-(i+1)+1 by omega, Nat.factorial_succ]
  refine mul_right_cancel₀ hp.ne' ?_
  calc
    _ = m.choose (i+1) * (i+1).factorial * (m-(i+1)).factorial := by
      rw [Nat.factorial_succ]
      ring
    _ = m.factorial :=
      Nat.choose_mul_factorial_mul_factorial (show i+1 ≤ m by omega)
    _ = m.choose i * i.factorial * (m-i).factorial :=
      (Nat.choose_mul_factorial_mul_factorial (show i ≤ m by omega)).symm
    _ = _ := by
      rw [hf]
      ring

lemma cap_ratio_four {m r : ℕ} (h : 5*(r+1) ≤ m) :
    4 * m.choose r ≤ m.choose (r+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r+1 by omega)
  rw [cap_choose_step m r (by omega)]
  calc
    _ = m.choose r * (4 * (r+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem weight_grow (hn : 10^10 ≤ n) (r : ℕ) (hr : 100*r ≤ 15*n) :
    8000 * hammingVolume n r < Nat.choose (n-1) (r+10) := by
  have hv : hammingVolume n r ≤ 2 * n.choose r := by
    induction r with
    | zero => simp [hammingVolume]
    | succ r ih =>
      specialize ih (by omega)
      have hh := cap_ratio_four (m := n) (r := r) (by omega)
      unfold hammingVolume at *
      rw [Finset.sum_range_succ]
      omega
  have he : n.choose r ≤ 2 * (n-1).choose r := by
    cases r with
    | zero => simp
    | succ r =>
      have he := Nat.choose_succ_succ (n-1) r
      simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ n by omega)] at he
      have h := cap_ratio_four (m := n-1) (r := r) (by omega)
      omega
  have ht (i : ℕ) (hi : i ≤ 10) : 4^i * (n-1).choose r ≤ (n-1).choose (r+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (cap_ratio_four (by omega))
  have h := ht 10 le_rfl
  have hp := Nat.choose_pos (show r ≤ n-1 by omega)
  norm_num at h
  omega

end NearCube
