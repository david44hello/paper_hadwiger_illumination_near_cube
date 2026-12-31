-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeEnergy

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S U R T A : Finset (Word m)} {v w : Word m} {i j : Fin m} {c : Bool}

theorem cube_ind_sq (U : Finset (Word m)) :
    (∑ v, cubeInd U v ^ 2) = (U.card:ℝ) := by
  unfold cubeInd
  simp only [ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp

theorem cube_adj_sum (U : Finset (Word m)) :
    (∑ v, cubeAdj (cubeInd U) v) = (m:ℝ)*U.card := by
  have he (i : Fin m) : (∑ v, cubeInd U (flipAt v i)) = (U.card:ℝ) := by
    rw [show (∑ v, cubeInd U (flipAt v i)) = ∑ v, cubeInd U v from
      Equiv.sum_comp (bitFlip i) (cubeInd U)]
    simp [cubeInd,← Finset.sum_filter,Finset.filter_mem_eq_inter]
  unfold cubeAdj
  rw [Finset.sum_comm]
  simp [he]

theorem cube_adj_zero (hv : v ∉ neighborsOf U) : cubeAdj (cubeInd U) v = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp [cubeInd,show flipAt v i ∉ U from fun hh => hv (in_neighbors.mpr ⟨i,hh⟩)]

theorem cube_cs (U : Finset (Word m)) :
    ((m:ℝ)*U.card)^2 ≤ (neighborsOf U).card * ∑ v, cubeAdj (cubeInd U) v ^ 2 := by
  rw [← cube_adj_sum]
  have h : (∑ v ∈ neighborsOf U, cubeAdj (cubeInd U) v) = ∑ v, cubeAdj (cubeInd U) v :=
    Finset.sum_subset (Finset.subset_univ _) fun _ _ hn => cube_adj_zero hn
  have h' : (∑ v ∈ neighborsOf U, cubeAdj (cubeInd U) v ^ 2) =
      ∑ v, cubeAdj (cubeInd U) v ^ 2 :=
    Finset.sum_subset (Finset.subset_univ _) fun _ _ hn => by simp [cube_adj_zero hn]
  rw [← h,← h']
  exact sq_sum_le_card_mul_sum_sq

theorem cube_adj_sq (hm : 3 ≤ m) (hu : 4 * U.card ≤ 2^m) :
    (∑ v, cubeAdj (cubeInd U) v ^ 2) ≤ ((m:ℝ)^2 - 2*(m-1)) * U.card := by
  have h := cube_spectrum_bound hm U
  rw [cube_parseval,cube_parseval,cube_ind_sq] at h
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h2 : (4:ℝ)*U.card ≤ (2:ℝ)^m := by exact_mod_cast hu
  have h3 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg (α := ℝ) U.card))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^m)
  linear_combination h + 2 * h3

theorem cube_expansion (hm : 3 ≤ m) (hu : 4 * U.card ≤ 2^m) :
    m^2 * U.card + 2*(m-1)*(neighborsOf U).card ≤ m^2*(neighborsOf U).card := by
  by_cases he : U = ∅
  · subst U
    have hh : neighborsOf (∅ : Finset (Word m)) = ∅ := by ext; simp
    simp [hh]
  have h1 := (cube_cs U).trans
    (mul_le_mul_of_nonneg_left (cube_adj_sq hm hu) (Nat.cast_nonneg _))
  have h2 : 0 < (U.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  have h3 : (m:ℝ)^2 * U.card + 2*(m-1)*(neighborsOf U).card ≤
      (m:ℝ)^2*(neighborsOf U).card := by
    apply le_of_mul_le_mul_right _ h2
    linear_combination h1
  have h4 : 1 ≤ m := by omega
  rw [show (m:ℝ) - 1 = ((m-1:ℕ):ℝ) by rw [Nat.cast_sub h4,Nat.cast_one]] at h3
  exact_mod_cast h3

end NearCube
