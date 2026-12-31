-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeSpectrum

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S U R T A : Finset (Word m)} {v w : Word m} {i j : Fin m} {c : Bool}

theorem cube_eig_sq (v : Word m) : cubeEig v ^ 2 ≤ (m:ℝ)^2 := by
  have h : |cubeEig v| ≤ (m:ℝ) := by
    calc
      _ ≤ ∑ i, |diagonal v i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _i : Fin m, (1:ℝ) := Finset.sum_congr rfl fun i _ => by
        rcases diagonal_entry v i with hh|hh <;> simp [hh]
      _ = _ := by simp
  simpa using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem cube_eig_gap (hm : 3 ≤ m) (v : Word m) (hf : v ≠ fun _ => false)
    (ht : v ≠ fun _ => true) : cubeEig v ^ 2 ≤ ((m:ℝ)-2)^2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ht
  have hdi : diagonal v i = -1 := by cases hh : v i <;> simp [diagonal,signedVertex,hh] at hi ⊢
  have hdj : diagonal v j = 1 := by cases hh : v j <;> simp [diagonal,signedVertex,hh] at hj ⊢
  have hi' : 2 ≤ ∑ k, (1 - diagonal v k) := by
    have hl : 1 - diagonal v i ≤ ∑ k, (1 - diagonal v k) :=
      Finset.single_le_sum (f := fun k => 1 - diagonal v k)
        (fun k _ => by rcases diagonal_entry v k with h|h <;> norm_num [h]) (Finset.mem_univ i)
    linarith
  have hj' : 2 ≤ ∑ k, (1 + diagonal v k) := by
    have hl : 1 + diagonal v j ≤ ∑ k, (1 + diagonal v k) :=
      Finset.single_le_sum (f := fun k => 1 + diagonal v k)
        (fun k _ => by rcases diagonal_entry v k with h|h <;> norm_num [h]) (Finset.mem_univ j)
    linarith
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hi' hj'
  have h : |cubeEig v| ≤ (m:ℝ)-2 := by unfold cubeEig; rw [abs_le]; constructor <;> linarith
  simpa using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem cube_coeff_bound (U : Finset (Word m)) (v : Word m) :
    cubeCoeff (cubeInd U) v ^ 2 ≤ (U.card:ℝ)^2 := by
  have h : |cubeCoeff (cubeInd U) v| ≤ U.card := by
    unfold cubeCoeff cubeInd
    simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    have h : ∀ w, |cubeChar v w| = 1 := fun w => by
      rcases sq_eq_one_iff.mp (show cubeChar v w ^ 2 = 1 by rw [sq,cube_char_sq])
        with h|h <;> simp [h]
    simp [h]
  simpa using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem cube_spectrum_bound (hm : 3 ≤ m) (U : Finset (Word m)) :
    (∑ v, cubeCoeff (cubeAdj (cubeInd U)) v ^ 2) ≤
      ((m:ℝ)-2)^2 * (∑ v, cubeCoeff (cubeInd U) v ^ 2) +
        2 * (4 * ((m:ℝ)-1) * U.card^2) := by
  let cost := 4 * ((m:ℝ)-1) * U.card^2
  let f : Word m := fun _ => false
  let t : Word m := fun _ => true
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hcost : 0 ≤ cost := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h1)) (by positivity)
  have h (v : Word m) :
      cubeCoeff (cubeAdj (cubeInd U)) v ^ 2 ≤
        ((m:ℝ)-2)^2 * cubeCoeff (cubeInd U) v ^ 2 +
        (if v = f then cost else 0) + (if v = t then cost else 0) := by
    rw [cube_eigen,mul_pow]
    have hle := mul_le_mul_of_nonneg_right (cube_eig_sq v)
      (sq_nonneg (cubeCoeff (cubeInd U) v))
    have he : cubeEig v ^ 2 * cubeCoeff (cubeInd U) v ^ 2 ≤
        ((m:ℝ)-2)^2 * cubeCoeff (cubeInd U) v ^ 2 + cost := by
      unfold cost
      have h2 := mul_le_mul_of_nonneg_left (cube_coeff_bound U v) (sub_nonneg.mpr h1)
      linear_combination hle + 4 * h2
    split_ifs with hf ht ht
    · linarith
    · linarith
    · linarith
    simpa using mul_le_mul_of_nonneg_right (cube_eig_gap hm v hf ht)
      (sq_nonneg (cubeCoeff (cubeInd U) v))
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun v _ => h v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  simp [cost]
  <;> linarith

end NearCube
