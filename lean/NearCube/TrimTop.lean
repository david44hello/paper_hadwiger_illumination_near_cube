-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Sampling
public import NearCube.LayerMarkov

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r j : ℕ} {μ : ℝ}

theorem trim_top (O H : Sample n) (w : Fin n → ℝ) (hH : H ⊆ O)
    (hO : sampleSum w O = O.card) (hw : ∀ i, 0 ≤ w i)
    (hl : ∀ i ∈ H, ∀ j ∈ O \ H, w j ≤ w i)
    (hμ : sampleSum w (O \ H) = ((O \ H).card:ℝ) * μ)
    (hne : 0 < (O \ H).card) (hr : 0 < r) (hbig : O.card ≤ 16 * H.card * r) :
    0 ≤ μ ∧ μ ≤ 1 ∧ ∀ i ∈ O \ H, w i - μ ≤ 16 * (r:ℝ) * (1 - μ) := by
  have hdisj : Disjoint (O \ H) H := by
    rw [Finset.disjoint_left]
    intro x hx
    exact (Finset.mem_sdiff.mp hx).2
  have hunion : (O \ H) ∪ H = O := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact hH hx
    · intro hx
      by_cases hxH : x ∈ H
      · exact Or.inr hxH
      · exact Or.inl ⟨hx, hxH⟩
  have hsum : sampleSum w (O \ H) + sampleSum w H = sampleSum w O := by
    unfold sampleSum
    rw [← Finset.sum_union hdisj, hunion]
  have hcard : (O \ H).card + H.card = O.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcardR : ((O \ H).card : ℝ) + (H.card : ℝ) = (O.card : ℝ) := by
    exact_mod_cast hcard
  have hneR : (0 : ℝ) < ((O \ H).card : ℝ) := Nat.cast_pos.mpr hne
  have hHpos : 0 < H.card := by
    by_contra h
    have h0 : H.card = 0 := by omega
    rw [h0, mul_zero, zero_mul] at hbig
    omega
  have hHposR : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr hHpos
  have hμ0 : 0 ≤ μ := by
    have h1 : 0 ≤ sampleSum w (O \ H) := Finset.sum_nonneg fun i _ => hw i
    nlinarith only [h1, hμ, hneR]
  have hμ_le : ∀ i ∈ H, μ ≤ w i := by
    intro i hi
    have h1 : ∑ j ∈ O \ H, w j ≤ ∑ _j ∈ O \ H, w i :=
      Finset.sum_le_sum fun j hj => hl i hi j hj
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    change sampleSum w (O \ H) ≤ _ at h1
    rw [hμ] at h1
    nlinarith only [h1, hneR]
  have hH_sum : (H.card : ℝ) * μ ≤ sampleSum w H := by
    have h1 : ∑ _i ∈ H, μ ≤ ∑ i ∈ H, w i :=
      Finset.sum_le_sum fun i hi => hμ_le i hi
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hOμ : (O.card : ℝ) * μ ≤ (O.card : ℝ) := by
    calc (O.card : ℝ) * μ
        = (((O \ H).card : ℝ) + (H.card : ℝ)) * μ := by rw [hcardR]
      _ = ((O \ H).card : ℝ) * μ + (H.card : ℝ) * μ := add_mul _ _ _
      _ ≤ sampleSum w (O \ H) + sampleSum w H := by linarith only [hμ, hH_sum]
      _ = (O.card : ℝ) := by rw [hsum, hO]
  have hOposR : (0 : ℝ) < (O.card : ℝ) := by linarith only [hneR, hHposR, hcardR]
  have hμ1 : μ ≤ 1 := by nlinarith only [hOμ, hOposR]
  refine ⟨hμ0, hμ1, ?_⟩
  intro i hi
  have hHi : (H.card : ℝ) * w i ≤ sampleSum w H := by
    have h1 : ∑ _k ∈ H, w i ≤ ∑ k ∈ H, w k :=
      Finset.sum_le_sum fun k hk => hl k hk i hi
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hdiff : (H.card : ℝ) * (w i - μ) ≤ (O.card : ℝ) * (1 - μ) := by
    calc (H.card : ℝ) * (w i - μ)
        = (H.card : ℝ) * w i - (H.card : ℝ) * μ := mul_sub _ _ _
      _ ≤ sampleSum w H - (H.card : ℝ) * μ := by linarith only [hHi]
      _ = sampleSum w O - sampleSum w (O \ H) - (H.card : ℝ) * μ := by linarith only [hsum]
      _ = (O.card : ℝ) - (((O \ H).card : ℝ) + (H.card : ℝ)) * μ := by rw [hO, hμ]; ring
      _ = (O.card : ℝ) - (O.card : ℝ) * μ := by rw [hcardR]
      _ = (O.card : ℝ) * (1 - μ) := by ring
  have hbigR : (O.card : ℝ) ≤ 16 * (H.card : ℝ) * (r : ℝ) := by
    exact_mod_cast hbig
  have hbound : (H.card : ℝ) * (w i - μ) ≤ (H.card : ℝ) * (16 * (r : ℝ) * (1 - μ)) := by
    calc (H.card : ℝ) * (w i - μ)
        ≤ (O.card : ℝ) * (1 - μ) := hdiff
      _ ≤ (16 * (H.card : ℝ) * (r : ℝ)) * (1 - μ) :=
          mul_le_mul_of_nonneg_right hbigR (sub_nonneg.mpr hμ1)
      _ = (H.card : ℝ) * (16 * (r : ℝ) * (1 - μ)) := by ring
  nlinarith only [hbound, hHposR]

end NearCube
