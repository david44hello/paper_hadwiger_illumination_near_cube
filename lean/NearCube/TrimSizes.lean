-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CapData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {p δ u q : ℝ}

theorem cap_round {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    ∃ k : ℕ, 1 ≤ k ∧ y ≤ k*x ∧ k*x ≤ 2*y := by
  let k := ⌈y/x⌉₊
  have hc : y ≤ k*x := (div_le_iff₀ hx).mp (Nat.le_ceil _)
  have hd : (k:ℝ)*x < y + x := by
    have h := Nat.ceil_lt_add_one (div_nonneg (hx.le.trans hy) hx.le)
    have ht := mul_lt_mul_of_pos_right h hx
    rw [add_mul,div_mul_cancel₀ _ hx.ne',one_mul] at ht
    exact ht
  refine ⟨k,?_,hc,by linarith⟩
  by_contra! hk
  have hh : k = 0 := by omega
  rw [hh,Nat.cast_zero,zero_mul] at hc
  linarith

theorem trim_sizes (h : CapLayer n r p δ u) (hu : u ≤ 24*q)
    (hq : q ≤ 1/10^8) :
    ∃ m l : ℕ, 1 ≤ m ∧ 1 ≤ l ∧ n ≤ 16*m*r ∧ 4*r*(m+l) ≤ n ∧ m+l ≤ n ∧
      1024*q ≤ l*u ∧ l*u ≤ 2048*q := by
  obtain ⟨m,hm,h1,h2⟩ := cap_round h.hu (show u ≤ 1/16 by linarith)
  obtain ⟨l,hl,h3,h4⟩ := cap_round h.hu (show u ≤ 1024*q by linarith [h.hu])
  have hr := h.hr
  have hn := h.hn
  have e : (n:ℝ) ≤ 16*m*r := by
    rw [← h.ratio]
    linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)]
  have f : 4*(r:ℝ)*(m+l:ℝ) ≤ n := by
    rw [← h.ratio]
    have hh : 4*((m:ℝ)*u+l*u) ≤ 1 := by linarith
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n)]
  have hf : 4*r*(m+l) ≤ n := by exact_mod_cast f
  have he : m+l ≤ n :=
    le_trans (Nat.le_mul_of_pos_left _ (show 0 < 4*r by omega)) hf
  exact ⟨m,l,hm,hl,by exact_mod_cast e,hf,he,h3,by linarith⟩

theorem trim_sample_size {l : ℕ} (h : CapLayer n r p δ u)
    (hl : 1024*q ≤ l*u) (hd : δ ≤ 64*q)
    (hbig : 200*u < δ) (ht : 262144*q < (r:ℝ)*δ) :
    ∃ j : ℕ, 1 ≤ j ∧ 2*j ≤ r ∧ j ≤ l ∧
      65536*q ≤ j*δ ∧ j*δ ≤ 131072*q := by
  obtain ⟨j,hj,h1,h2⟩ := cap_round h.hδ (show δ ≤ 65536*q by linarith [h.hδ])
  have ha : 2*(j:ℝ) ≤ r := by
    apply le_of_mul_le_mul_right _ h.hδ
    linarith
  have hb : (j:ℝ) ≤ l := by
    apply le_of_mul_le_mul_right _ h.hu
    linarith [mul_le_mul_of_nonneg_left hbig.le (Nat.cast_nonneg j)]
  exact ⟨j,hj,by exact_mod_cast ha,by exact_mod_cast hb,h1,by linarith⟩

end NearCube
