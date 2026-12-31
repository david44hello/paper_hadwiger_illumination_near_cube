-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LayerJump
public import NearCube.ExchangeFourth

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {s : ℕ} {O : Sample n} {w : Fin n → ℝ}

theorem jump_bounds (hw : sampleSum w O = 0) (hs : 2*s ≤ O.card)
    {A : Sample n} (ha : A ∈ O.powersetCard s) :
    s * squareSum w O ≤ jumpVariance O w A ∧
    jumpVariance O w A ≤ O.card * squareSum w A + s * squareSum w O := by
  rw [variance_formula ha w hw]
  have h0 : 0 ≤ squareSum w A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hn : 2 * (s:ℝ) ≤ O.card := by exact_mod_cast hs
  have hsq : (sampleSum w A)^2 ≤ s * squareSum w A := by
    rw [← (Finset.mem_powersetCard.mp ha).2]
    exact sq_sum_le_card_mul_sum_sq (s := A) (f := w)
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hn) h0]
  · linarith

theorem sample_moments (hw : sampleSum w O = 0) (hn : 0 < O.card) (hs : 2*s ≤ O.card) :
    (O.powersetCard s).card * (s * squareSum w O) ≤
      2 * O.card * (∑ A ∈ O.powersetCard s, (sampleSum w A)^2) ∧
    (∑ A ∈ O.powersetCard s, (sampleSum w A)^4) ≤
      3 * squareSum w O * (∑ A ∈ O.powersetCard s, (sampleSum w A)^2) := by
  constructor
  · rw [← sampling_second hw]
    have hh := Finset.sum_le_sum (fun A ha => (jump_bounds hw hs (A := A) ha).1)
    rwa [Finset.sum_const,nsmul_eq_mul] at hh
  have hV (A : Sample n) (ha : A ∈ O.powersetCard s) :
      jumpVariance O w A ≤ 2 * O.card * squareSum w O := by
    have h1 : squareSum w A ≤ squareSum w O :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powersetCard.mp ha).1
        (fun _ _ _ => sq_nonneg _)
    have h2 : (s:ℝ) ≤ O.card := by exact_mod_cast (show s ≤ O.card by omega)
    have h3 : 0 ≤ squareSum w O := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith [(jump_bounds hw hs ha).2,
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) O.card),
      mul_le_mul_of_nonneg_right h2 h3]
  have hp : (0:ℝ) < O.card := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 * O.card by positivity)
  refine (exchange_fourth hw s).trans ?_
  have hh := Finset.sum_le_sum (s := O.powersetCard s)
    (fun A hA => mul_le_mul_of_nonneg_right (hV A hA) (sq_nonneg (sampleSum w A)))
  rw [← Finset.mul_sum] at hh
  linarith

end NearCube
