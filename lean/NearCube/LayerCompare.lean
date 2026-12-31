-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.WeightGrow

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem layer_compare (n r : ℕ) (hr : 100*r ≤ 15*n) :
    n.choose r ≤ hammingVolume n r ∧ hammingVolume n r ≤ 2*n.choose r ∧
    n * hammingVolume n (r-1) ≤ 3 * r * n.choose r + (if r = 0 then n else 0) := by
  have hu (j : ℕ) (hj : j ≤ r) : hammingVolume n j ≤ 2 * n.choose j := by
    induction j with
    | zero => simp [hammingVolume]
    | succ j ih =>
      specialize ih (by omega)
      have hh := cap_ratio_four (m := n) (r := j) (by omega)
      unfold hammingVolume at *
      rw [Finset.sum_range_succ]
      omega
  refine ⟨?_,hu _ le_rfl,?_⟩
  · exact Finset.single_le_sum (f := Nat.choose n) (fun i _ => Nat.zero_le _)
      (show r ∈ Finset.range (r+1) by simp)
  cases r with
  | zero => simp [hammingVolume]
  | succ j =>
    rw [Nat.succ_sub_one, if_neg (by omega : j+1 ≠ 0),add_zero]
    refine (Nat.mul_le_mul_left n (hu j (by omega))).trans ?_
    rw [show 3*(j+1)*n.choose (j+1) = 3*(n.choose (j+1)*(j+1)) by ring,
      cap_choose_step n j (by omega)]
    calc
      _ = (2*n) * n.choose j := by ring
      _ ≤ 3*(n-j) * n.choose j := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

end NearCube
