-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ExchangeMean
public import NearCube.LayerJump
public import NearCube.LayerMarkov
public import NearCube.LayerMoments

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {s : ℕ} {O : Sample n} {w : Fin n → ℝ}

private theorem pair_bound {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (x : ℝ) :
    (a + b) * x ≤ x^2/2 + 2*M^2 := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have h : (a + b)^2 ≤ (2*M)^2 :=
    sq_le_sq' (by linarith [ha'.1, hb'.1]) (by linarith [ha'.2, hb'.2])
  nlinarith [sq_nonneg (x - (a + b)), h]

private theorem swap_term {a b M d x y : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hd : y = x - d) :
    ((a + b) * d) * (x^2 - y^2) ≤
      (1/2) * (d^2 * x^2) + (1/2) * (d^2 * y^2) + 4 * M^2 * d^2 := by
  have e : x^2 - y^2 = d * (x + y) := by
    rw [hd]
    ring
  have hx := pair_bound ha hb x
  have hy := pair_bound ha hb y
  calc ((a + b) * d) * (x^2 - y^2)
      = d^2 * ((a + b) * x + (a + b) * y) := by
        rw [e]
        ring
    _ ≤ d^2 * ((x^2/2 + 2*M^2) + (y^2/2 + 2*M^2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hx hy) (sq_nonneg d)
    _ = (1/2) * (d^2 * x^2) + (1/2) * (d^2 * y^2) + 4 * M^2 * d^2 := by
        ring

private theorem jump_reverse (w : Fin n → ℝ) (q : Exchange n) :
    jump w (reverseSwap q) = -jump w q := by
  change w q.2.2 - w q.2.1 = -(w q.2.1 - w q.2.2)
  ring

private theorem jump_square (w : Fin n → ℝ) (q : Exchange n) :
    jump (fun i => (w i)^2) q = (w q.2.1 + w q.2.2) * jump w q := by
  change (w q.2.1)^2 - (w q.2.2)^2 = (w q.2.1 + w q.2.2) * (w q.2.1 - w q.2.2)
  ring

private theorem reversed_second (O : Sample n) (s : ℕ) (w : Fin n → ℝ) :
    (∑ q ∈ exchanges O s, (jump w q)^2 * (sampleSum w (reverseSwap q).1)^2) =
      ∑ q ∈ exchanges O s, (jump w q)^2 * (sampleSum w q.1)^2 := by
  calc (∑ q ∈ exchanges O s, (jump w q)^2 * (sampleSum w (reverseSwap q).1)^2)
      = ∑ q ∈ exchanges O s,
          (jump w (reverseSwap q))^2 * (sampleSum w (reverseSwap q).1)^2 := by
        refine Finset.sum_congr rfl ?_
        intro q _
        rw [jump_reverse w q, neg_sq]
    _ = ∑ q ∈ exchanges O s, (jump w q)^2 * (sampleSum w q.1)^2 :=
        exchange_sum O s (fun q => (jump w q)^2 * (sampleSum w q.1)^2)

private theorem covariance_exchange (O : Sample n) (s : ℕ) (w : Fin n → ℝ)
    {M : ℝ} (hm : ∀ i ∈ O, |w i| ≤ M) :
    (∑ q ∈ exchanges O s, jump (fun i => (w i)^2) q *
        ((sampleSum w q.1)^2 - (sampleSum w (reverseSwap q).1)^2)) ≤
      (1/2) * (∑ q ∈ exchanges O s, (jump w q)^2 * (sampleSum w q.1)^2) +
      (1/2) * (∑ q ∈ exchanges O s,
        (jump w q)^2 * (sampleSum w (reverseSwap q).1)^2) +
      4 * M^2 * (∑ q ∈ exchanges O s, (jump w q)^2) := by
  have hterm : ∀ q ∈ exchanges O s,
      jump (fun i => (w i)^2) q *
        ((sampleSum w q.1)^2 - (sampleSum w (reverseSwap q).1)^2) ≤
      (1/2) * ((jump w q)^2 * (sampleSum w q.1)^2) +
      (1/2) * ((jump w q)^2 * (sampleSum w (reverseSwap q).1)^2) +
      4 * M^2 * (jump w q)^2 := by
    intro q hq
    have info := exchange_info hq
    have hsub : q.1 ⊆ O := (Finset.mem_powersetCard.mp info.1).1
    rw [jump_square w q]
    exact swap_term (hm _ (hsub info.2.1)) (hm _ info.2.2.1) (exchange_sub w hq)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

private theorem covariance_core (hw : sampleSum w O = 0) (s : ℕ)
    {M : ℝ} (hm : ∀ i ∈ O, |w i| ≤ M) :
    (O.card:ℝ) * (∑ A ∈ O.powersetCard s, squareSum w A * (sampleSum w A)^2) ≤
      s * squareSum w O * (∑ A ∈ O.powersetCard s, (sampleSum w A)^2) +
      (∑ A ∈ O.powersetCard s, jumpVariance O w A * (sampleSum w A)^2)/2 +
      4 * O.card * M^2 * (∑ A ∈ O.powersetCard s, (sampleSum w A)^2) := by
  have h1 : (∑ q ∈ exchanges O s, jump (fun i => (w i)^2) q *
        ((sampleSum w q.1)^2 - (sampleSum w (reverseSwap q).1)^2)) =
      2 * ∑ A ∈ O.powersetCard s,
        ((O.card:ℝ) * squareSum w A - (s:ℝ) * squareSum w O) * (sampleSum w A)^2 :=
    exchange_identity O s (fun i => (w i)^2) (fun A => (sampleSum w A)^2)
  have h2 : (∑ q ∈ exchanges O s, (jump w q)^2 * (sampleSum w q.1)^2) =
      ∑ A ∈ O.powersetCard s, jumpVariance O w A * (sampleSum w A)^2 :=
    exchange_variance O s w (fun A => (sampleSum w A)^2)
  have h3 := reversed_second O s w
  have h4 : (∑ q ∈ exchanges O s, (jump w q)^2) =
      2 * (O.card:ℝ) * ∑ A ∈ O.powersetCard s, (sampleSum w A)^2 := by
    have h : (∑ q ∈ exchanges O s, (jump w q)^2 * (1:ℝ)) =
        ∑ A ∈ O.powersetCard s, jumpVariance O w A * (1:ℝ) :=
      exchange_variance O s w (fun _ => (1:ℝ))
    simp only [mul_one] at h
    exact h.trans (sampling_second hw s)
  have h5 : (∑ A ∈ O.powersetCard s,
        ((O.card:ℝ) * squareSum w A - (s:ℝ) * squareSum w O) * (sampleSum w A)^2) =
      (O.card:ℝ) * (∑ A ∈ O.powersetCard s, squareSum w A * (sampleSum w A)^2) -
      ((s:ℝ) * squareSum w O) * (∑ A ∈ O.powersetCard s, (sampleSum w A)^2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro A _
    ring
  have h6 := covariance_exchange O s w hm
  rw [h1, h5, h3, h2, h4] at h6
  linarith

theorem layer_covariance (hw : sampleSum w O = 0) (s : ℕ)
    {M : ℝ} (hm : ∀ i ∈ O, |w i| ≤ M) :
    let T := O.powersetCard s
    (O.card:ℝ) * (∑ A ∈ T, squareSum w A * (sampleSum w A)^2) ≤
      s * squareSum w O * (∑ A ∈ T, (sampleSum w A)^2) +
      (∑ A ∈ T, jumpVariance O w A * (sampleSum w A)^2)/2 +
      4 * O.card * M^2 * (∑ A ∈ T, (sampleSum w A)^2) := by
  intro T
  exact covariance_core hw s hm

end NearCube
