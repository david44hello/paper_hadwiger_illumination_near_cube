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

theorem layer_avoid (h : s ≤ O.card) {D : Sample n} (hd : D ⊆ O) :
    O.card * (O.powersetCard s).card ≤
      O.card * ((O \ D).powersetCard s).card + s * D.card * (O.powersetCard s).card := by
  let ind : Fin n → ℝ := fun i => if i ∈ D then 1 else 0
  have hind0 : ∀ i, 0 ≤ ind i := by
    intro i
    by_cases hi : i ∈ D
    · simp only [ind, if_pos hi]
      exact zero_le_one
    · simp only [ind, if_neg hi]
      exact le_rfl
  have hsum_O : ∑ i ∈ O, ind i = (D.card : ℝ) := by
    have h1 : ∑ i ∈ D, ind i = ∑ i ∈ O, ind i := by
      refine Finset.sum_subset hd ?_
      intro i _ hiD
      simp only [ind, if_neg hiD]
    have h2 : ∑ i ∈ D, ind i = ∑ _i ∈ D, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hiD => ?_
      simp only [ind, if_pos hiD]
    rw [← h1, h2, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt :
      (O.powersetCard s).filter (fun A => ∑ i ∈ A, ind i < 1) = (O \ D).powersetCard s := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hAO, hAs⟩, hlt⟩
      refine ⟨?_, hAs⟩
      intro i hiA
      refine Finset.mem_sdiff.mpr ⟨hAO hiA, fun hiD => ?_⟩
      have hle : ind i ≤ ∑ j ∈ A, ind j := Finset.single_le_sum (fun j _ => hind0 j) hiA
      have hi1 : ind i = 1 := by simp only [ind, if_pos hiD]
      linarith
    · rintro ⟨hAOD, hAs⟩
      refine ⟨⟨fun i hiA => (Finset.mem_sdiff.mp (hAOD hiA)).1, hAs⟩, ?_⟩
      have hzero : ∑ i ∈ A, ind i = 0 := by
        refine Finset.sum_eq_zero fun i hiA => ?_
        have hiD : i ∉ D := (Finset.mem_sdiff.mp (hAOD hiA)).2
        simp only [ind, if_neg hiD]
      rw [hzero]
      exact zero_lt_one
  have htot := layer_total O s ind
  rw [hsum_O] at htot
  have hthresh := layer_threshold (O.powersetCard s) ind hind0 1
  simp only [hfilt, mul_one] at hthresh
  have hreal :
      ((O.card * (O.powersetCard s).card : ℕ) : ℝ) ≤
        ((O.card * ((O \ D).powersetCard s).card +
          s * D.card * (O.powersetCard s).card : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_mul]
    calc
      (O.card : ℝ) * ((O.powersetCard s).card : ℝ)
          ≤ (O.card : ℝ) * ((∑ A ∈ O.powersetCard s, ∑ i ∈ A, ind i) +
              (((O \ D).powersetCard s).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hthresh (Nat.cast_nonneg O.card)
      _ = (O.card : ℝ) * (∑ A ∈ O.powersetCard s, ∑ i ∈ A, ind i) +
            (O.card : ℝ) * (((O \ D).powersetCard s).card : ℝ) := by rw [mul_add]
      _ = ((O.powersetCard s).card : ℝ) * (s : ℝ) * (D.card : ℝ) +
            (O.card : ℝ) * (((O \ D).powersetCard s).card : ℝ) := by rw [htot]
      _ = (O.card : ℝ) * (((O \ D).powersetCard s).card : ℝ) +
            (s : ℝ) * (D.card : ℝ) * ((O.powersetCard s).card : ℝ) := by ring
  exact Nat.cast_le.mp hreal

end NearCube
