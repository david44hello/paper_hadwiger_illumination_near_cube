-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrimKeep
public import NearCube.LayerFourth

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {w : Fin n → ℝ} {μ δ q p u M : ℝ} {P : Sample n}

theorem trim_degree (h : CapLayer n r p δ u) (hP : 4*r*(n-P.card) ≤ n) :
    3*n ≤ 4*P.card ∧ 0 < P.card ∧ 2*r ≤ P.card := by
  have hr := h.hr
  have hn := h.hn
  have h1 := Nat.mul_le_mul_right (n-P.card) (show 4 ≤ 4*r by omega)
  omega

theorem trim_small (h : CapLayer n r p δ u) (hw : RareCap n r δ q w)
    (hP : 4*r*(n-P.card) ≤ n) (hμ : sampleSum w P = P.card * μ)
    (hm : ∀ i ∈ P, |w i - μ| ≤ M) (ha : 0 < δ + r*(1-μ)) :
    (r:ℝ) * squareSum (fun i => w i-μ) P ≤ 384*q*P.card*M^2 ∧
      δ + r*(1-μ) ≤ 32*q*M := by
  obtain ⟨_,hn,hs⟩ := trim_degree h hP
  have he : sampleSum (fun i => w i-μ) P = 0 := by
    unfold sampleSum
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    exact sub_eq_zero.mpr hμ
  have hr := h.hr
  have ht := h.hn
  exact layer_small he hn hs hm ha hw.hq.le (by linarith [hw.small])
    (layer_rare hw (by omega) (by omega) hP μ)

theorem trim_first (h : CapLayer n r p δ u) (hw : RareCap n r δ q w)
    (hP : 4*r*(n-P.card) ≤ n) (hμ : sampleSum w P = P.card * μ) (hu : μ ≤ 1)
    (ht : ∀ i ∈ P, w i - μ ≤ 16 * (r:ℝ) * (1-μ)) :
    δ ≤ 64*q ∧ 4*(r:ℝ)*squareSum (fun i => w i-μ) P ≤ P.card := by
  let d := (r:ℝ)*(1-μ)
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu)
  have hm : ∀ i ∈ P, |w i - μ| ≤ 1+16*d := by
    intro i hi
    rw [abs_le]
    constructor <;> unfold d at * <;> linarith [ht i hi,hw.nonneg i]
  obtain ⟨hv,h1⟩ := trim_small h hw hP hμ hm (add_pos_of_pos_of_nonneg h.hδ hd)
  change δ + d ≤ 32*q*(1+16*d) at h1
  have h2 : δ + d ≤ 64*q := by
    linarith [h.hδ,mul_le_mul_of_nonneg_right hw.small hd]
  refine ⟨by linarith,?_⟩
  have h3 : (1+16*d)^2 ≤ 4 := by
    have h4 : 1+16*d ≤ 2 := by linarith [h.hδ,hw.small]
    nlinarith
  have h5 : 4 * (384*q*(1+16*d)^2) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left h3 hw.hq.le,hw.small]
  linarith only [hv,mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg P.card)]

end NearCube
