-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EqualData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {H : Finset (Fin m)} {y : Euc m} {b v : Word m}
  {u : Coords m} {a : Word m → Coords m}

private lemma loss_term_bounds (t : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ max t 0 - t * r ∧ max t 0 - t * r ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, abs_of_nonneg ht]
    constructor
    · apply sub_nonneg.mpr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.2 ht
    · exact sub_le_self _ (mul_nonneg ht hr.1)
  · rw [max_eq_right ht, abs_of_nonpos ht, zero_sub]
    constructor
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg ht hr.1)
    · apply neg_le_neg
      simpa only [mul_one] using mul_le_mul_of_nonpos_left hr.2 ht

private lemma form_smul_coeff (c : ℝ) (u : Coords m) (x : Euc m) :
    form (c • u) x = c * form u x := by
  rw [form_apply, form_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_assoc c (u i) (x i)

theorem joint_loss (hj : joint k y a) (v : Word m)
    (J : Finset (Fin m)) (hJ : J.card = k) :
    loss (a v) y ≤ ∑ i ∈ J, |a v i| := by
  let w : Word m := fun i => if 0 ≤ a v i then true else false
  obtain ⟨x, hx, hfixed, hform⟩ := hj J hJ w
  calc
    loss (a v) y ≤ loss (a v) x := by
      rw [loss_eq, loss_eq]
      exact sub_le_sub le_rfl (hform v)
    _ = ∑ i ∈ J, (max (a v i) 0 - a v i * x i) := by
      unfold loss
      symm
      apply Finset.sum_subset (Finset.subset_univ J)
      intro i _ hi
      rw [hfixed i hi]
      change max (a v i) 0 - a v i * (if w i then (1 : ℝ) else 0) = 0
      by_cases h : 0 ≤ a v i
      · simp [w, h, max_eq_left h]
      · simp [w, h, max_eq_right (lt_of_not_ge h).le]
    _ ≤ ∑ i ∈ J, |a v i| := by
      exact Finset.sum_le_sum fun i _ => (loss_term_bounds (a v i) (hx i)).2

theorem scale_joint (hy : y ∈ unitCube m) (hj : joint k y a) :
    joint k y (fun v => scaleForm k y (a v)) := by
  intro J hJ w
  obtain ⟨x, hx, hfixed, hform⟩ := hj J hJ w
  refine ⟨x, hx, hfixed, ?_⟩
  intro v
  have hl : 0 ≤ loss (a v) y := by
    unfold loss
    exact Finset.sum_nonneg fun i _ => (loss_term_bounds (a v i) (hy i)).1
  have hs : 0 ≤ (k : ℝ) / loss (a v) y :=
    div_nonneg (Nat.cast_nonneg _) hl
  change form (scaleForm k y (a v)) x ≤ form (scaleForm k y (a v)) y
  unfold scaleForm
  rw [form_smul_coeff, form_smul_coeff]
  exact mul_le_mul_of_nonneg_left (hform v) hs

end NearCube
