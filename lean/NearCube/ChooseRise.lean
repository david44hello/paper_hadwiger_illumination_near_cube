-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.WeightGrow
public import NearCube.Sampling

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r j : ℕ} {μ : ℝ}

theorem choose_rise (hr : 1 ≤ r) (hn : r ≤ n) (hj : 1 ≤ j) (hj' : 2*j ≤ r)
    {u : ℝ} (hu : 0 < u) (he : u * n = r) :
    (u/2)^j * (n.choose r:ℝ) ≤ u * (n.choose (r+1-j):ℝ) := by
  have hbase : ∀ k : ℕ, 2*k ≤ r → (u/2)^k*(n.choose r:ℝ) ≤ n.choose (r-k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h2
      specialize ih (by omega)
      let i := r - (k+1)
      have hi : i < n := by unfold i; omega
      have hh : (n.choose (r-k):ℝ) * (i+1:ℝ) = n.choose i * ((n:ℝ)-i) := by
        rw [show r-k = i+1 by unfold i; omega,← Nat.cast_sub hi.le]
        exact_mod_cast cap_choose_step n i hi
      have hb : (r:ℝ) ≤ 2*((i:ℝ)+1) := by
        exact_mod_cast (show r ≤ 2*(i+1) by unfold i; omega)
      rw [pow_succ',mul_assoc]
      apply (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ u/2)).trans
      change _ ≤ (n.choose i:ℝ)
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))
      linarith only [hh,congrArg (fun x : ℝ => x*n.choose (r-k)) he,
        mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (n.choose (r-k))),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (n.choose i))]
  have hh := hbase (j-1) (by omega)
  rw [show r-(j-1) = r+1-j by omega] at hh
  rw [← Nat.sub_add_cancel hj,pow_succ',mul_assoc,Nat.sub_add_cancel hj]
  exact mul_le_mul (by linarith) hh (by positivity) hu.le

end NearCube
