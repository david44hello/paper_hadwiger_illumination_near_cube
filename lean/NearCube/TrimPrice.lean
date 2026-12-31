-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CapData
public import NearCube.ChooseBounds
public import NearCube.ChooseRise

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r j l : ℕ} {w : Fin n → ℝ} {δ q p u : ℝ}

theorem trim_price (h : CapLayer n r p δ u) (hw : RareCap n r δ q w)
    (hl : 1024*q ≤ l*u) (hj : 1 ≤ j) (hj' : 2*j ≤ r)
    (hjl : j ≤ l) (hm : (j:ℝ)*δ ≤ 131072*q)
    (hb : l.choose j * n.choose (r+1-j) ≤ j * weightCount w (r+δ)) :
    (δ/256)^j ≤ (j:ℝ)*q*p := by
  have hr := h.hr
  have hn := h.hn
  have hd := h.hδ
  have hu := h.hu
  have hq := hw.hq
  have hf : (l.choose j:ℝ) * n.choose (r+1-j) ≤ j*(weightCount w (r+δ):ℝ) := by
    exact_mod_cast hb
  rw [hw.count] at hf
  have he : (j:ℝ)*(δ/256) ≤ l*(u/2) := by linarith
  have hh : (δ/256)^j ≤ (l.choose j:ℝ)*(u/2)^j := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (j:ℝ)^j by positivity)
    rw [← mul_pow]
    apply (pow_le_pow_left₀ (by positivity) he j).trans
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (choose_root_lower hjl) (by positivity)
  have hp := choose_rise hr (by omega) hj hj' hu h.ratio
  have hc : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos (show r ≤ n by omega)
  apply le_of_mul_le_mul_right _ hc
  calc
    _ ≤ l.choose j * ((u/2)^j * (n.choose r:ℝ)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hh hc.le
    _ ≤ l.choose j * (u * (n.choose (r+1-j):ℝ)) :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    _ ≤ (j:ℝ)*q*u*n.choose r := by
      linarith only [mul_le_mul_of_nonneg_left hf hu.le]
    _ ≤ _ := by gcongr; exact h.compare.1.le

end NearCube
