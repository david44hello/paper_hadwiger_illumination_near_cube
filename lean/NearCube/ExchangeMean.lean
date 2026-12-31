-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Sampling

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {s : ℕ} {O : Sample n} {w : Fin n → ℝ}

private theorem sum_jump {A : Sample n} (h : A ∈ O.powersetCard s) (w : Fin n → ℝ) :
    (∑ i ∈ A, ∑ j ∈ O \ A, (w i - w j)) =
      O.card * sampleSum w A - s * sampleSum w O := by
  obtain ⟨ha,hc⟩ := Finset.mem_powersetCard.mp h
  have he : (∑ j ∈ O \ A, w j) = (∑ j ∈ O, w j) - ∑ j ∈ A, w j :=
    eq_sub_of_add_eq (Finset.sum_sdiff ha)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum,sampleSum,he,Finset.card_sdiff_of_subset ha,Nat.cast_sub
    (show s ≤ O.card by rw [← hc]; exact Finset.card_le_card ha),hc]
  ring

theorem exchange_average (O : Sample n) (s : ℕ) (w : Fin n → ℝ) (F : Sample n → ℝ) :
    (∑ q ∈ exchanges O s, jump w q * F q.1) =
      ∑ A ∈ O.powersetCard s, (O.card * sampleSum w A - s * sampleSum w O) * F A := by
  rw [exchanges,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [← sum_jump hA w,Finset.sum_product,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  rfl

theorem exchange_identity (O : Sample n) (s : ℕ) (w : Fin n → ℝ) (F : Sample n → ℝ) :
    (∑ q ∈ exchanges O s, jump w q * (F q.1 - F (reverseSwap q).1)) =
      2 * ∑ A ∈ O.powersetCard s, (O.card * sampleSum w A - s * sampleSum w O) * F A := by
  have h := exchange_sum O s (fun q => jump w q * F q.1)
  have hr (q : Exchange n) : jump w (reverseSwap q) = - jump w q := by
    simp [jump,reverseSwap]
  simp only [hr,neg_mul,Finset.sum_neg_distrib] at h
  simp only [mul_sub,Finset.sum_sub_distrib,← exchange_average]
  linarith

theorem exchange_variance (O : Sample n) (s : ℕ) (w : Fin n → ℝ) (F : Sample n → ℝ) :
    (∑ q ∈ exchanges O s, (jump w q)^2 * F q.1) =
      ∑ A ∈ O.powersetCard s, jumpVariance O w A * F A := by
  rw [exchanges,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [jumpVariance,Finset.sum_product,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  rfl

theorem sampling_second (hw : sampleSum w O = 0) (s : ℕ) :
    (∑ A ∈ O.powersetCard s, jumpVariance O w A) =
      2 * O.card * ∑ A ∈ O.powersetCard s, (sampleSum w A)^2 := by
  have h := exchange_identity O s w (sampleSum w)
  have h1 : (∑ q ∈ exchanges O s,
      jump w q * (sampleSum w q.1 - sampleSum w (reverseSwap q).1)) =
      ∑ q ∈ exchanges O s, (jump w q)^2 * 1 := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [exchange_sub w hq]; ring
  rw [h1,exchange_variance O s w (fun _ => 1)] at h
  simp only [hw,mul_zero,sub_zero,mul_one,mul_assoc,← Finset.mul_sum] at h
  simpa only [mul_assoc,pow_two] using h

end NearCube
