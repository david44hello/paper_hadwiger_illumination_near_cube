-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FarHalfSign

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

theorem average_excess (u : Coords n) (S : Finset (Fin n)) (hr : S.card ≤ r) :
    (2:ℝ)^n * ((∑ i ∈ S, |u i|) - 1/2) ≤ 2^r * (∑ v, signExcess u v) := by
  let F := freeCube (alignWord u) Sᶜ
  have hn (w : Word n) : 0 ≤ signExcess u w := le_max_right _ _
  have upper (f : Equiv.Perm (Word n)) :
      ∑ v ∈ F, signExcess u (f v) ≤ ∑ v, signExcess u v := by
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      (f := fun v => signExcess u (f v)) (fun v _ _ => hn (f v))
    exact hsum.trans_eq (Equiv.sum_comp f (signExcess u))
  have h := Finset.sum_le_sum (s := F) (fun v hv => excess_pair u S v hv)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at h
  have hs : (F.card:ℝ) * ((∑ i ∈ S, |u i|) - 1/2) ≤ ∑ v, signExcess u v := by
    have hu : ∑ v ∈ F, signExcess u v ≤ ∑ v, signExcess u v := upper (Equiv.refl _)
    linarith only [h,hu,upper (opposite Sᶜ)]
  have hc : (2:ℝ)^S.card * (F.card:ℝ) = 2^n := by
    dsimp [F]
    rw [free_cube_card,Nat.cast_pow,Nat.cast_ofNat,← pow_add,Finset.card_add_card_compl,
      Fintype.card_fin]
  have ht := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2^S.card)
  rw [← mul_assoc,hc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr)
    (Finset.sum_nonneg (fun v _ => hn v)))

theorem total_excess (U : Fin n → Coords n) (S : Fin n → Finset (Fin n))
    (hr : ∀ i, (S i).card ≤ r) (hf : ∀ v, (∑ i, signExcess (U i) v) ≤ 1) :
    ∑ i, ∑ j ∈ S i, |U i j| ≤ (n:ℝ)/2 + 2^r := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => average_excess (U i) (S i) (hr i))
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Finset.sum_comm
      (f := fun i v => signExcess (U i) v)] at h
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hf v)
  simp [Word] at ht
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^n)).mp
  linarith only [h,mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 2^r)]

end NearCube
