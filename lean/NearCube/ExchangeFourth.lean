-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ExchangeMean

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {s : ℕ} {O : Sample n} {w : Fin n → ℝ}

private theorem pair_fourth (x y : ℝ) :
    2 * ((x-y) * (x^3-y^3)) ≤ 3 * ((x-y)^2*x^2) + 3 * ((y-x)^2*y^2) := by
  nlinarith [sq_nonneg ((x-y)^2)]

/-- Exchange a selected and an unselected index. Pair each exchange
with its reverse before estimating the cubic difference. -/
theorem exchange_fourth (hw : sampleSum w O = 0) (s : ℕ) :
    2 * O.card * (∑ A ∈ O.powersetCard s, (sampleSum w A)^4) ≤
      3 * ∑ A ∈ O.powersetCard s, jumpVariance O w A * (sampleSum w A)^2 := by
  let S := exchanges O s
  let g (q : Exchange n) := (jump w q)^2 * (sampleSum w q.1)^2
  let f (q : Exchange n) :=
    jump w q * ((sampleSum w q.1)^3 - (sampleSum w (reverseSwap q).1)^3)
  have hpt (q : Exchange n) (hq : q ∈ S) : 2 * f q ≤ 3 * g q + 3 * g (reverseSwap q) := by
    have hr : jump w (reverseSwap q) = -jump w q := by simp [jump,reverseSwap]
    unfold f g
    rw [hr,exchange_sub w hq]
    have hv := pair_fourth (sampleSum w q.1) (sampleSum w q.1 - jump w q)
    convert hv using 1 <;> ring
  have hf : (∑ q ∈ S, f q) = 2 * O.card * ∑ A ∈ O.powersetCard s, (sampleSum w A)^4 := by
    rw [show (∑ q ∈ S, f q) = _ from exchange_identity O s w (fun A => (sampleSum w A)^3)]
    simp only [hw,mul_zero,sub_zero,mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    ring
  have hg : (∑ q ∈ S, g q) = ∑ A ∈ O.powersetCard s, jumpVariance O w A * (sampleSum w A)^2 :=
    exchange_variance O s w (fun A => (sampleSum w A)^2)
  have he : (∑ q ∈ S, g (reverseSwap q)) = ∑ q ∈ S, g q := exchange_sum O s g
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    he,hf,hg] at hsum
  linarith

end NearCube
