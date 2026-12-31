-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FrameData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

private lemma layer_uniform (O : Finset (Fin n)) (r : ℕ) :
    ∃ c : ℝ, ∀ w : Fin n → ℝ,
      (∑ A ∈ O.powersetCard r, ∑ i ∈ A, w i) = c * ∑ i ∈ O, w i := by
  let S := O.powersetCard r
  refine ⟨(S.card : ℝ) - (Nat.choose (O.card - 1) r : ℝ), ?_⟩
  intro w
  calc
    _ = ∑ A ∈ S, ∑ i ∈ O, if i ∈ A then w i else 0 := by
      refine Finset.sum_congr rfl ?_
      intro A hA
      have hsub : A ⊆ O := (Finset.mem_powersetCard.mp hA).1
      have heq : O.filter (fun i => i ∈ A) = A := by
        ext i
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [← Finset.sum_filter, heq]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have herase : S.filter (fun A => i ∉ A) = (O.erase i).powersetCard r := by
        ext A
        simp only [S, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hsub, hc⟩, hn⟩
          refine ⟨?_, hc⟩
          intro j hj
          exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hj), hsub hj⟩
        · rintro ⟨hsub, hc⟩
          refine ⟨⟨?_, hc⟩, ?_⟩
          · intro j hj
            exact (Finset.mem_erase.mp (hsub hj)).2
          · intro hiA
            exact (Finset.mem_erase.mp (hsub hiA)).1 rfl
      have hcount : (S.filter (fun A => i ∉ A)).card =
          Nat.choose (O.card - 1) r := by
        rw [herase, Finset.card_powersetCard, Finset.card_erase_of_mem hi]
      calc
        _ = ∑ A ∈ S, (w i - (if i ∉ A then w i else 0)) := by
          refine Finset.sum_congr rfl ?_
          intro A _
          by_cases ha : i ∈ A <;> simp [ha]
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_filter,
            Finset.sum_const, Finset.sum_const, hcount,
            nsmul_eq_mul, nsmul_eq_mul, sub_mul]

lemma layer_total (O : Finset (Fin n)) (r : ℕ) (w : Fin n → ℝ) :
    (O.card : ℝ) * (∑ A ∈ O.powersetCard r, ∑ i ∈ A, w i) =
      ((O.powersetCard r).card : ℝ) * (r : ℝ) * (∑ i ∈ O, w i) := by
  obtain ⟨c, hc⟩ := layer_uniform O r
  have h : ((O.powersetCard r).card : ℝ) * (r : ℝ) = c * O.card := by
    calc
      _ = ∑ _A ∈ O.powersetCard r, (r : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ A ∈ O.powersetCard r, ∑ _i ∈ A, (1 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro A hA
        rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          (Finset.mem_powersetCard.mp hA).2]
      _ = _ := by
        rw [hc (fun _ => 1), Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hc w, h]
  ring

lemma layer_threshold (S : Finset (Finset (Fin n))) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (L : ℝ) :
    (S.card : ℝ) * L ≤ (∑ A ∈ S, ∑ i ∈ A, w i) +
      ((S.filter (fun A => ∑ i ∈ A, w i < L)).card : ℝ) * L := by
  calc
    _ = ∑ _A ∈ S, L := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ A ∈ S, ((∑ i ∈ A, w i) +
        (if (∑ i ∈ A, w i) < L then L else 0)) := by
      refine Finset.sum_le_sum ?_
      intro A _
      by_cases h : (∑ i ∈ A, w i) < L
      · rw [if_pos h]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hw0 i)
      · rw [if_neg h, add_zero]
        exact le_of_not_gt h
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]

theorem layer_markov (O : Finset (Fin n)) {r : ℕ} (hr : 4*r < O.card)
    (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i) {L : ℝ} (hL : 0 < L) (hw : ∑ i ∈ O, w i ≤ 4*L) :
    Nat.choose O.card r ≤ O.card *
      ((O.powersetCard r).filter (fun A => ∑ i ∈ A, w i < L)).card := by
  let S := O.powersetCard r
  let G := S.filter (fun A => ∑ i ∈ A, w i < L)
  have hr' : 4 * (r : ℝ) + 1 ≤ (O.card : ℝ) := by
    exact_mod_cast (show 4 * r + 1 ≤ O.card by omega)
  have hmass : (O.card : ℝ) * (∑ A ∈ S, ∑ i ∈ A, w i) =
      (S.card : ℝ) * (r : ℝ) * (∑ i ∈ O, w i) :=
    layer_total O r w
  have hmarkov : (S.card : ℝ) * L ≤
      (∑ A ∈ S, ∑ i ∈ A, w i) + (G.card : ℝ) * L :=
    layer_threshold S w hw0 L
  have h1 := mul_le_mul_of_nonneg_left hmarkov
    (show (0 : ℝ) ≤ (O.card : ℝ) by positivity)
  rw [mul_add, hmass] at h1
  have h2 := mul_le_mul_of_nonneg_left hw
    (show (0 : ℝ) ≤ (S.card : ℝ) * (r : ℝ) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hr'
    (show (0 : ℝ) ≤ (S.card : ℝ) * L by positivity)
  have hbound : (S.card : ℝ) * L ≤ (O.card : ℝ) * (G.card : ℝ) * L := by
    linear_combination h1 + h2 + h3
  have hnat : S.card ≤ O.card * G.card := by
    exact_mod_cast (le_of_mul_le_mul_right hbound hL)
  have hcard : S.card = Nat.choose O.card r := by
    simp only [S, Finset.card_powersetCard]
  rw [← hcard]
  exact hnat

end NearCube
