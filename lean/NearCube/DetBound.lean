-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Enclosure

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

/-- Apply x ≤ exp (x - 1) to every eigenvalue of the Gram matrix.
Equality in the resulting trace bound forces each row to have full length. -/
theorem det_bound (M : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i, (∑ j, (M i j)^2) ≤ 1) :
    |M.det| ≤ 1 ∧ (|M.det| = 1 → ∀ i, (∑ j, (M i j)^2) = 1) := by
  let A := M * M.conjTranspose
  have hp : A.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
  let e := hp.isHermitian.eigenvalues
  have ht : A.trace = ∑ i, e i := by
    simpa [e] using hp.isHermitian.trace_eq_sum_eigenvalues
  have hd : |M.det|^2 = ∏ i, e i := by
    have hv : A.det = ∏ i, e i := by
      simpa [e] using hp.isHermitian.det_eq_prod_eigenvalues
    rw [← hv]
    simp [A, Matrix.det_mul, pow_two]
  have hh : |M.det|^2 ≤ Real.exp (A.trace - ∑ _i : Fin n, (1:ℝ)) := by
    rw [hd,ht,← Finset.sum_sub_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => hp.eigenvalues_nonneg i)
      fun i _ => by linarith [Real.add_one_le_exp (e i - 1)]
  have hk (i : Fin n) : A i i = ∑ j, (M i j)^2 := by
    simp [A,Matrix.mul_apply,pow_two]
  have hu (i : Fin n) : A i i ≤ 1 := (hk i).trans_le (h i)
  have hc : A.trace ≤ ∑ _i : Fin n, (1:ℝ) :=
    Finset.sum_le_sum fun i _ => hu i
  constructor
  · have hv := hh.trans (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hc))
    nlinarith
  intro he i
  rw [he,one_pow] at hh
  have hl := sub_nonneg.mp (Real.one_le_exp_iff.mp hh)
  rw [← hk]
  apply (hu i).antisymm
  by_contra! hlt
  exact hl.not_gt (Finset.sum_lt_sum (fun j _ => hu j) ⟨i,Finset.mem_univ i,hlt⟩)

end NearCube
