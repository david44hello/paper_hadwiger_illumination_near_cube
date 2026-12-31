-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LayerMoments
public import NearCube.LayerProb
public import NearCube.LayerMarkov

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {s : ℕ} {O : Sample n} {w : Fin n → ℝ}

/-- A sample at or below the mean occurs on at least s/(24N) of the layer. -/
theorem layer_fraction (hw : sampleSum w O = 0) (hn : 0 < O.card) (hs : 2*s ≤ O.card) :
    (O.powersetCard s).card * s ≤ 24 * O.card *
      ((O.powersetCard s).filter fun A => sampleSum w A ≤ 0).card := by
  let T := O.powersetCard s
  let V := ∑ A ∈ T, (sampleSum w A)^2
  let B := T.filter fun A => sampleSum w A ≤ 0
  have hn' : (0:ℝ) < O.card := by exact_mod_cast hn
  have hA : 0 ≤ squareSum w O := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : (∑ A ∈ T, sampleSum w A) = 0 := by
    have hh := layer_total O s w
    change (O.card:ℝ) * (∑ A ∈ T, sampleSum w A) = T.card * (s:ℝ) * sampleSum w O at hh
    rw [hw,mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn'.ne'
  rcases hV.eq_or_lt with hz | hv
  · have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (f := fun A => (sampleSum w A)^2) (s := T) (fun A _ => sq_nonneg _)).mp hz.symm
    have he : B = T := Finset.filter_true_of_mem fun A ha => by
      have := hzero A ha
      nlinarith
    change T.card * s ≤ 24 * O.card * B.card
    rw [he,mul_comm T.card]
    exact Nat.mul_le_mul_right _ (by omega)
  have ha : 0 < squareSum w O := by
    by_contra! h
    have hz := hA.antisymm h
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (f := fun i => (w i)^2) (s := O) (fun i _ => sq_nonneg _)).mp hz.symm
    apply hv.ne'
    apply Finset.sum_eq_zero
    intro A hA'
    have hh : sampleSum w A = 0 := by
      apply Finset.sum_eq_zero
      exact fun i hi => sq_eq_zero_iff.mp (hzero i ((Finset.mem_powersetCard.mp hA').1 hi))
    rw [hh]; norm_num
  obtain ⟨h1,h2⟩ := sample_moments hw hn hs
  have ht := (layer_prob T (sampleSum w) hm).trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hb : V ≤ 12 * B.card * squareSum w O := by
    apply le_of_mul_le_mul_right _ hv
    change V^2 ≤ 4 * (B.card:ℝ) * (3 * squareSum w O * V) at ht
    linarith only [ht]
  have hc : (T.card:ℝ)*s ≤ 24 * O.card * (B.card:ℝ) := by
    apply le_of_mul_le_mul_right _ ha
    have hh := mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 2*O.card by positivity)
    unfold V at hh
    change (T.card:ℝ)*(s*squareSum w O) ≤
      2 * O.card * ∑ A ∈ T, (sampleSum w A)^2 at h1
    linarith
  exact_mod_cast hc

end NearCube
