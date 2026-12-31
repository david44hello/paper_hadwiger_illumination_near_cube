-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.Balance

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma balance_row_coord {X : Set (Euc n)} (b : Balance K X i) (l : Fin n) :
    2 * |b.row l| ≤ ∑ j, |b.cov j l| := by
  let f : Fin b.size → ℝ :=
    fun j => if 0 < b.cov j i then b.cov j l else -b.cov j l
  have hf : 2 * b.row l = ∑ j, f j := by
    calc
      2 * b.row l = 2 * b.row l - ∑ j, b.cov j l := by
        rw [b.zero_sum l, sub_zero]
      _ = ∑ j, f j := by
        unfold Balance.row
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        by_cases hj : 0 < b.cov j i
        · simp [f, hj, two_mul]
        · simp [f, hj]
  calc
    2 * |b.row l| = |2 * b.row l| := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    _ = |∑ j, f j| := by rw [hf]
    _ ≤ ∑ j, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |b.cov j l| := by
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hj : 0 < b.cov j i <;> simp [f, hj]

private lemma balance_row_width {X : Set (Euc n)} (b : Balance K X i)
    (x : Euc n) (hx : x ∈ K) (y : Euc n) (hy : y ∈ K) :
    form b.row x - form b.row y ≤ b.cost := by
  let u : Fin b.size → Euc n :=
    fun j => if 0 < b.cov j i then x else y
  have hu : ∀ j, u j ∈ K := by
    intro j
    by_cases hj : 0 < b.cov j i
    · simpa [u, hj] using hx
    · simpa [u, hj] using hy
  calc
    form b.row x - form b.row y =
        ∑ l, (b.row l * x l - b.row l * y l) := by
      rw [form_apply, form_apply, Finset.sum_sub_distrib]
    _ = ∑ l, ∑ j, b.cov j l * u j l := by
      refine Finset.sum_congr rfl ?_
      intro l _
      calc
        b.row l * x l - b.row l * y l =
            b.row l * x l - b.row l * y l + (∑ j, b.cov j l) * y l := by
          rw [b.zero_sum l, zero_mul, add_zero]
        _ = ∑ j, b.cov j l * u j l := by
          simp only [Balance.row, Finset.sum_mul, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro j _
          by_cases hj : 0 < b.cov j i <;> simp [u, hj]
    _ = ∑ j, form (b.cov j) (u j) := by
      simp only [form_apply]
      exact Finset.sum_comm
    _ ≤ b.cost := by
      unfold Balance.cost
      exact Finset.sum_le_sum fun j _ => b.support j (u j) (hu j)

theorem balance_row {X : Set (Euc n)} (b : Balance K X i) :
    b.row i = 1 ∧ 2 * offNorm i b.row ≤ b.mass ∧
    ∀ x ∈ K, ∀ y ∈ K, form b.row x - form b.row y ≤ b.cost := by
  refine ⟨?_, ?_, balance_row_width b⟩
  · unfold Balance.row
    rw [← b.positive]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases hj : 0 < b.cov j i
    · rw [if_pos hj, max_eq_left hj.le]
    · rw [if_neg hj, max_eq_right (le_of_not_gt hj)]
  · calc
      2 * offNorm i b.row =
          ∑ l ∈ Finset.univ.erase i, 2 * |b.row l| := by
        rw [offNorm, Finset.mul_sum]
      _ ≤ ∑ l ∈ Finset.univ.erase i, ∑ j, |b.cov j l| := by
        exact Finset.sum_le_sum fun l _ => balance_row_coord b l
      _ = b.mass := by
        unfold Balance.mass offNorm
        exact Finset.sum_comm

end NearCube
