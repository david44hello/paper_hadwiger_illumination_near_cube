-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LayerBaseline

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {p δ u q : ℝ} {w : Fin n → ℝ}

structure CapLayer (n r : ℕ) (p δ u : ℝ) : Prop where
  hr : 1 ≤ r
  hn : 100*r ≤ 15*n
  hp : 0 < p
  hδ : 0 < δ
  h1 : δ ≤ 1
  hu : 0 < u
  ratio : u*n = r
  size : (n:ℝ)*p = r+δ

structure RareCap (n r : ℕ) (δ q : ℝ) (w : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  total : sampleSum w Finset.univ = n
  count : (weightCount w (r+δ) : ℝ) = q*n.choose r
  hq : 0 < q
  small : q ≤ 1/10^8

theorem CapLayer.compare (h : CapLayer n r p δ u) : u < p ∧ p ≤ 2*u ∧ p ≤ 1 := by
  have h1 := h.hr
  have hn := h.hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr : (1:ℝ) ≤ r := by exact_mod_cast h1
  have hs : 100*(r:ℝ) ≤ 15*n := by exact_mod_cast hn
  refine ⟨?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hn'.le
    linarith [h.ratio,h.size,h.hδ]
  · apply le_of_mul_le_mul_left _ hn'
    linarith [h.ratio,h.size,h.h1]
  · apply le_of_mul_le_mul_left _ hn'
    linarith [h.size,h.h1]

theorem cap_rescale (hn : 0 < n) (p : ℝ) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ sampleSum w Finset.univ = n ∧
      weightCount w ((n:ℝ)*p) = capCount n p := by
  obtain ⟨v,hv,hs,he⟩ := weight_count_attained hn p
  refine ⟨fun i => n*v i,fun i => mul_nonneg (Nat.cast_nonneg n) (hv i),?_,?_⟩
  · simp [sampleSum,← Finset.mul_sum,hs]
  · rw [← he]
    unfold weightCount
    simp_rw [← Finset.mul_sum,mul_lt_mul_iff_right₀ (show (0:ℝ) < n by positivity)]

theorem cap_rescale_upper (hn : 0 < n) (p : ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : sampleSum w Finset.univ ≤ n) :
    capCount n p ≤ weightCount w ((n:ℝ)*p) := by
  let v := fun i => (w i + (1 - sampleSum w Finset.univ / n)) / (n:ℝ)
  have hn' : (0:ℝ) < n := by positivity
  have hd : 0 ≤ 1 - sampleSum w Finset.univ / n :=
    sub_nonneg.mpr ((div_le_iff₀ hn').mpr (by simpa using hs))
  have hv : ∀ i, 0 ≤ v i := fun i => div_nonneg (add_nonneg (hw i) hd) hn'.le
  have he : ∑ i, v i = 1 := by
    simp only [v,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sampleSum]
    field_simp
    <;> ring
  have h0 : capCount n p ≤ weightCount v p :=
    Nat.sInf_le (s := {a : ℕ | ∃ z : Fin n → ℝ, (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1 ∧
      weightCount z p = a}) ⟨v,hv,he,rfl⟩
  apply h0.trans
  apply Finset.card_le_card
  intro A ha
  obtain ⟨hA,hlt⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨hA,?_⟩
  simp only [v,← Finset.sum_div,div_lt_iff₀ hn',Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul] at hlt
  linarith [mul_nonneg (Nat.cast_nonneg A.card) hd]

end NearCube
