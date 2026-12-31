-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrimMean

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {w : Fin n → ℝ} {μ δ q p u : ℝ} {P L : Sample n}

theorem sample_mean (w : Fin n → ℝ) (P : Sample n) (hne : 0 < P.card) :
    ∃ ν : ℝ, sampleSum w P = P.card * ν :=
  ⟨sampleSum w P / P.card, (mul_div_cancel₀ _ (by positivity : (P.card:ℝ) ≠ 0)).symm⟩

theorem trim_light (h : CapLayer n r p δ u) (hw : RareCap n r δ q w)
    (hO : 4*r*(n-(P \ L).card) ≤ n) (hl : L ⊆ P) (hL : 1024*q ≤ L.card*u)
    (ht : ∀ i ∈ L, ∀ j ∈ P \ L, w i ≤ w j)
    (hμ : sampleSum w P = P.card * μ) (hu : μ ≤ 1)
    (hb : ∀ i ∈ P, w i - μ ≤ 16 * (r:ℝ) * (1-μ)) :
    δ/4 < u * sampleSum (fun i => 1-w i) L := by
  by_contra! hc
  obtain ⟨hn,hpos,_⟩ := trim_degree h hO
  obtain ⟨ν,hν⟩ := sample_mean w _ hpos
  have hh := trim_mean_bound h hl hn hμ hν hu hc
  have hl' := trim_low_bound h hw.hq hL ht hc
  let a := δ + r*(1-ν)
  have h1 : 0 ≤ r*(1-μ) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu)
  have h2 : r*(1-μ) ≤ a := by unfold a; linarith [h.hδ]
  have h3 : 2*δ ≤ 3*a := by unfold a; linarith
  have ha : 0 < a := by linarith [h.hδ]
  have hr : (1:ℝ) ≤ r := by exact_mod_cast h.hr
  have hr' : (0:ℝ) < r := by linarith
  have hv : -a ≤ 1-ν ∧ 1-ν ≤ a := by
    have h4 := mul_le_mul_of_nonneg_right hr ha.le
    have h5 : a = δ + r*(1-ν) := rfl
    constructor
    · apply le_of_mul_le_mul_left _ hr'
      linarith
    · apply le_of_mul_le_mul_left _ hr'
      linarith [h.hδ]
  have hq := hw.hq
  have hm : ∀ i ∈ P \ L, |w i - ν| ≤ 17*a+δ/(4096*q) := by
    intro i hi
    have hi' := hb i (Finset.mem_sdiff.mp hi).1
    have h0 : 0 ≤ δ/(4096*q) := div_nonneg h.hδ.le (by positivity)
    rw [abs_le]
    constructor <;> linarith [hl' i hi,hv.1,hv.2]
  have hs : a ≤ 32*q*(17*a+δ/(4096*q)) := (trim_small h hw hO hν hm ha).2
  have he : 4096*q*(δ/(4096*q)) = δ := mul_div_cancel₀ _ (by positivity)
  linarith only [he,hs,mul_le_mul_of_nonneg_right hw.small ha.le,h3,ha]

end NearCube
