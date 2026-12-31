-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LayerCost
public import NearCube.LayerAvoid
public import NearCube.CapData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r s : ℕ} {O P : Sample n} {w : Fin n → ℝ} {μ δ q : ℝ}

theorem layer_kept (hn : 0 < n) (hs : s ≤ n) (hO : 4*s*(n-O.card) ≤ n) :
    3 * n.choose s ≤ 4 * (O.powersetCard s).card := by
  have hh := layer_avoid (O := (Finset.univ : Sample n)) (s := s)
    (by simpa using hs) (Finset.subset_univ (Finset.univ \ O))
  rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ O),
    Finset.card_sdiff_of_subset (Finset.subset_univ O),
    Finset.card_powersetCard, Finset.card_fin] at hh
  apply Nat.le_of_mul_le_mul_left _ hn
  nlinarith [Nat.mul_le_mul_right (n.choose s) hO]

theorem layer_rare (h : RareCap n r δ q w) (hn : 0 < n) (hr : r ≤ n)
    (hO : 4*r*(n-O.card) ≤ n) (μ : ℝ) :
    (((O.powersetCard r).filter fun A => sampleSum (fun i => w i-μ) A <
      δ + r*(1-μ)).card:ℝ) ≤ 2*q*(O.powersetCard r).card := by
  have hs : ((O.powersetCard r).filter fun A => sampleSum (fun i => w i-μ) A <
      δ + r*(1-μ)).card ≤ weightCount w (r+δ) := by
    apply Finset.card_le_card
    intro A ha
    obtain ⟨hA,hlt⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    simp only [sampleSum, Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      (Finset.mem_powersetCard.mp hA).2] at hlt
    linarith
  apply le_trans (Nat.cast_le.mpr hs : (_:ℝ) ≤ _)
  rw [h.count]
  have hh : (n.choose r:ℝ) ≤ 2*(O.powersetCard r).card := by
    exact_mod_cast (show n.choose r ≤ 2*(O.powersetCard r).card by
      have := layer_kept hn hr hO
      omega)
  linarith only [mul_le_mul_of_nonneg_left hh h.hq.le]

theorem layer_many (hn : 0 < n) (hs : s ≤ n) (hO : 4*s*(n-O.card) ≤ n)
    (hsub : O ⊆ P) (hp : 0 < P.card) (hs' : 2*s ≤ P.card)
    (hμ : sampleSum w P = P.card * μ) (hu : μ ≤ 1)
    (hv : 4*(s:ℝ)*squareSum (fun i => w i - μ) P ≤ P.card) :
    n.choose s ≤ 2 * ((O.powersetCard s).filter fun A => sampleSum w A ≤ (s:ℝ)+1).card := by
  let v := fun i => w i - μ
  have he : sampleSum v P = 0 := by
    unfold v sampleSum
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    exact sub_eq_zero.mpr hμ
  have ht := layer_cost he hs'
  have hb := layer_bad P v s
  let B := (P.powersetCard s).filter fun A => 1 < sampleSum v A
  have hbad : 4 * B.card ≤ (P.powersetCard s).card := by
    have h1 : 4 * (B.card:ℝ) ≤ (P.powersetCard s).card := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < P.card by positivity)
      change 4*(s:ℝ)*squareSum v P ≤ P.card at hv
      unfold B
      linarith only [ht,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg P.card),
        mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (P.powersetCard s).card)]
    exact_mod_cast h1
  have hbc : (P.powersetCard s).card ≤ n.choose s := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_choose s (by simpa using Finset.card_le_univ P)
  let G := (O.powersetCard s).filter fun A => sampleSum w A ≤ (s:ℝ)+1
  have hh : O.powersetCard s ⊆ G ∪ B := by
    intro A ha
    obtain ⟨hsub',hc⟩ := Finset.mem_powersetCard.mp ha
    by_cases hx : sampleSum w A ≤ (s:ℝ)+1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,hx⟩)
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub'.trans hsub,hc⟩,?_⟩
    simp only [v,sampleSum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hc]
    unfold sampleSum at hx
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg s)]
  have hc := (Finset.card_le_card hh).trans (Finset.card_union_le G B)
  have hk := layer_kept hn hs hO
  change n.choose s ≤ 2 * G.card
  omega

end NearCube
