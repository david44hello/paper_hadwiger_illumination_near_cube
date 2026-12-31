-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Sampling

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem variance_formula {n : ℕ} {O A : Sample n} {s : ℕ} (ha : A ∈ O.powersetCard s)
    (w : Fin n → ℝ) (hw : sampleSum w O = 0) :
    jumpVariance O w A =
      ((O.card:ℝ)-2*s)*squareSum w A + s*squareSum w O + 2*(sampleSum w A)^2 := by
  obtain ⟨ha,hc⟩ := Finset.mem_powersetCard.mp ha
  have h1 : (∑ j ∈ O \ A, w j) = -sampleSum w A := by
    have ht := Finset.sum_sdiff ha (f := w)
    exact eq_neg_of_add_eq_zero_left (ht.trans hw)
  have h2 : (∑ j ∈ O \ A, (w j)^2) = squareSum w O - squareSum w A :=
    eq_sub_of_add_eq (Finset.sum_sdiff ha)
  have hrow (i : Fin n) :
      (∑ j ∈ O \ A, (w i - w j)^2) =
      ((O.card:ℝ)-s) * (w i)^2 + 2 * sampleSum w A * w i + (squareSum w O-squareSum w A) := by
    simp_rw [sub_sq]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, h1,h2,Finset.card_sdiff_of_subset ha,Nat.cast_sub (Finset.card_le_card ha),hc]
    ring
  unfold jumpVariance
  simp_rw [hrow]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,hc]
  unfold sampleSum squareSum
  ring

end NearCube
