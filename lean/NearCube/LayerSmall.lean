-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LayerCost
public import NearCube.LayerProb

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n s : ℕ} {O : Sample n} {w : Fin n → ℝ} {M a q : ℝ}

/-- A small lower tail forces both small variance and a small threshold.
Here B is the number of samples, V their total second moment. -/
theorem small_tail_numbers {B V : ℝ} (hb : 0 < B) (hv : 0 ≤ V) (hm : 0 ≤ M)
    (ha : 0 < a) (hq : 0 ≤ q) (hsmall : 192 * q ≤ 1)
    (h1 : V ≤ 96 * q * (V + B*M^2))
    (h2 : B * a^2 ≤ 2*q*(B*a^2 + V)) :
    V ≤ 192 * q * B * M^2 ∧ a ≤ 32 * q * M := by
  have h3 : V ≤ 192 * q * B * M^2 := by
    linarith only [h1, mul_le_mul_of_nonneg_right hsmall hv]
  refine ⟨h3, ?_⟩
  have h4 : B*a^2 ≤ 4*q*V := by
    linarith only [h2, mul_le_mul_of_nonneg_right
      (show 4*q ≤ 1 by linarith) (show 0 ≤ B*a^2 by positivity)]
  have h5 := h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h6 : a^2 ≤ 768*q^2*M^2 := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [h5]
  have h7 : 0 ≤ 32*q*M := by positivity
  nlinarith [sq_nonneg (q*M)]

theorem layer_small_numbers (hw : sampleSum w O = 0)
    (hn : 0 < O.card) (hs : 2*s ≤ O.card) (ha : 0 < a) (hm : 0 ≤ M)
    (hq : 0 ≤ q) (hsmall : 192*q ≤ 1)
    (hprob : (((O.powersetCard s).filter fun A => sampleSum w A < a).card:ℝ) ≤
      2*q*(O.powersetCard s).card)
    (h4 : let T := O.powersetCard s
          let V := ∑ A ∈ T, (sampleSum w A)^2
          (T.card:ℝ) * (∑ A ∈ T, (sampleSum w A)^4) ≤ 12 * V * (V + T.card*M^2)) :
    (s:ℝ) * squareSum w O ≤ 384*q*O.card*M^2 ∧ a ≤ 32*q*M := by
  let T := O.powersetCard s
  let V := ∑ A ∈ T, (sampleSum w A)^2
  let Z := ∑ A ∈ T, (sampleSum w A)^4
  let B := (T.card:ℝ)
  have hb : 0 < B := by
    unfold B T
    rw [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_pos (show s ≤ O.card by omega)
  have hv : 0 ≤ V := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hz : 0 ≤ Z := Finset.sum_nonneg (fun _ _ => by positivity)
  have h0 := layer_centered hw hn s
  have h1 : V ≤ 96 * q * (V + B*M^2) := by
    rcases hv.eq_or_lt with hh | hh
    · rw [← hh]; positivity
    have hh' : ((T.filter fun A => sampleSum w A ≤ 0).card:ℝ) ≤ 2*q*B := by
      apply le_trans _ hprob
      exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right T
        (fun A _ (h : sampleSum w A ≤ 0) => h.trans_lt ha))
    have hp : V^2 ≤ 4 * (2*q*B) * Z :=
      (layer_prob T (sampleSum w) h0).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' (by norm_num)) hz)
    change B*Z ≤ 12 * V * (V + B*M^2) at h4
    apply le_of_mul_le_mul_left _ hh
    linarith only [hp, mul_le_mul_of_nonneg_left h4 hq]
  have h2 : B * a^2 ≤ 2*q*(B*a^2 + V) := by
    have h' := (layer_tail T (sampleSum w) h0 ha).trans
      (mul_le_mul_of_nonneg_right hprob (show 0 ≤ B*a^2 + V by positivity))
    change B^2*a^2 ≤ 2*q*B*(B*a^2 + V) at h'
    apply le_of_mul_le_mul_left _ hb
    linarith only [h']
  obtain ⟨hV,ha'⟩ := small_tail_numbers hb hv hm ha hq hsmall h1 h2
  refine ⟨?_,ha'⟩
  apply le_of_mul_le_mul_left _ hb
  have hh : B * (s*squareSum w O) ≤ 2 * O.card * V := (sample_moments hw hn hs).1
  linarith only [hh,mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg O.card)]

end NearCube
