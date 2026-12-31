-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LayerSmall
public import NearCube.LayerCovariance

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n s : ℕ} {O : Sample n} {w : Fin n → ℝ} {M a q : ℝ}

theorem layer_fourth (hw : sampleSum w O = 0) (hn : 0 < O.card) (hs : 2*s ≤ O.card)
    (hm : ∀ i ∈ O, |w i| ≤ M) :
    let T := O.powersetCard s
    let V := ∑ A ∈ T, (sampleSum w A)^2
    (T.card:ℝ) * (∑ A ∈ T, (sampleSum w A)^4) ≤ 12 * V * (V + T.card*M^2) := by
  intro T V
  let J := ∑ A ∈ T, jumpVariance O w A * (sampleSum w A)^2
  let Y := ∑ A ∈ T, squareSum w A * (sampleSum w A)^2
  have ht : J ≤ O.card * Y + s * squareSum w O * V := by
    unfold J Y V
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A ha => ?_
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (jump_bounds hw hs ha).2 (sq_nonneg _)
  have hc : (O.card:ℝ) * Y ≤ s*squareSum w O*V + J/2 + 4*O.card*M^2*V :=
    layer_covariance hw s hm
  have hq : 2 * O.card * (∑ A ∈ T, (sampleSum w A)^4) ≤
      12 * s * squareSum w O * V + 24 * O.card * M^2 * V := by
    have hq' : 2 * O.card * (∑ A ∈ T, (sampleSum w A)^4) ≤ 3*J := exchange_fourth hw s
    linarith only [ht,hc,hq']
  have hv : 0 ≤ V := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hh : (T.card:ℝ) * (s*squareSum w O) ≤ 2 * O.card * V := (sample_moments hw hn hs).1
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*O.card by positivity)
  linarith only [mul_le_mul_of_nonneg_left hh hv,
    mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg T.card)]

theorem layer_small (hw : sampleSum w O = 0) (hn : 0 < O.card) (hs : 2*s ≤ O.card)
    (hm : ∀ i ∈ O, |w i| ≤ M) (ha : 0 < a)
    (hq : 0 ≤ q) (hsmall : 192*q ≤ 1)
    (hprob : (((O.powersetCard s).filter fun A => sampleSum w A < a).card:ℝ) ≤
      2*q*(O.powersetCard s).card) :
    (s:ℝ) * squareSum w O ≤ 384*q*O.card*M^2 ∧ a ≤ 32*q*M := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hn
  exact layer_small_numbers hw hn hs ha ((abs_nonneg _).trans (hm i hi)) hq hsmall
    hprob (layer_fourth hw hn hs hm)

end NearCube
