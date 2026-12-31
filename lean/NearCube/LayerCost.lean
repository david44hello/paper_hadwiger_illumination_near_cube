-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LayerMoments
public import NearCube.LayerMarkov
public import NearCube.LayerTail

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n s : ℕ} {O : Sample n} {w : Fin n → ℝ}

theorem layer_centered (hw : sampleSum w O = 0) (hn : 0 < O.card) (s : ℕ) :
    (∑ A ∈ O.powersetCard s, sampleSum w A) = 0 := by
  have hf := layer_total O s w
  change (O.card:ℝ) * _ = _ * sampleSum w O at hf
  rw [hw,mul_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_left (by positivity)

/-- A bound uniform over smaller sample sizes, in unnormalized form. -/
theorem layer_cost (hw : sampleSum w O = 0) (hs : 2*s ≤ O.card) :
    (O.card:ℝ) * (∑ A ∈ O.powersetCard s, (sampleSum w A)^2) ≤
      (O.powersetCard s).card * (s * squareSum w O) := by
  have hh := Finset.sum_le_sum (fun A ha => (jump_bounds hw hs (A := A) ha).2)
  rw [sampling_second hw,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at hh
  have ht := layer_total O s (fun i => (w i)^2)
  change (O.card:ℝ) * (∑ A ∈ O.powersetCard s, squareSum w A) =
      _ * squareSum w O at ht
  rw [ht] at hh
  linarith only [hh]

theorem layer_bad (O : Sample n) (w : Fin n → ℝ) (s : ℕ) :
    (((O.powersetCard s).filter fun A => 1 < sampleSum w A).card:ℝ) ≤
      ∑ A ∈ O.powersetCard s, (sampleSum w A)^2 := by
  calc
    _ = ∑ _A ∈ (O.powersetCard s).filter (fun A => 1 < sampleSum w A), (1 : ℝ) := by simp
    _ ≤ _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun A h => ?_
      split <;> nlinarith [sq_nonneg (sampleSum w A)]

end NearCube
