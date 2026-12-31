-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CapDesign

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r k j : ℕ} {δ p u : ℝ}

namespace CapDesign

variable (C : CapDesign n r p δ)

def weights (i : Fin n) : ℝ := 1 + C.d/r - (if i ∈ C.L then (100*C.t)⁻¹ else 0)

theorem level_sum (A : Sample n) :
    sampleSum C.weights A =
      A.card*(1+C.d/r) - (A ∩ C.L).card/(100*C.t) := by
  have he : A.filter (fun i => i ∈ C.L) = A ∩ C.L := by ext; simp
  unfold sampleSum weights
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,he,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,div_eq_mul_inv _ (100*C.t)]

theorem cost (h : CapLayer n r p δ u) :
    capCount n p ≤ weightCount C.weights (r+δ) := by
  have hr := h.hr
  have ht := C.large
  have hn := h.hn
  have hd := h.hp.trans_le C.low
  have ht' : 0 < C.t := by linarith
  rw [← h.size]
  apply cap_rescale_upper (by omega)
  · intro i
    have hi : (100*C.t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hd' : 0 ≤ C.d/r := by positivity
    unfold weights
    split <;> linarith
  rw [level_sum,Finset.univ_inter,Finset.card_fin,mul_add,mul_one,← mul_div_assoc]
  apply sub_le_iff_le_add.mpr
  rw [add_le_add_iff_left,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [C.lower]

theorem hits (h : CapLayer n r p δ u) (A : Sample n) (he : A.card = r+j)
    (ha : sampleSum C.weights A < r+δ) :
    100*(j:ℝ)*C.t < (A ∩ C.L).card := by
  have hr := h.hr
  have hd := h.hp.trans_le C.low
  have ht : 0 < C.t := by linarith [C.large]
  have hl : (j:ℝ) < (A ∩ C.L).card/(100*C.t) := by
    rw [C.level_sum,he,Nat.cast_add] at ha
    have he' : (r:ℝ) * (C.d/r) = C.d := mul_div_cancel₀ _ (by positivity)
    linarith [C.high,mul_nonneg (Nat.cast_nonneg (α := ℝ) j)
      (show 0 ≤ C.d/r by positivity)]
  linarith only [(lt_div_iff₀ (by positivity)).mp hl]

end CapDesign

end NearCube
