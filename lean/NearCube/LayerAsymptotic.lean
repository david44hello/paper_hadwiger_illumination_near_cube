-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ChooseEntropy
public import NearCube.LayerBaseline

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n k : ℕ} {p : ℝ}

theorem entropy_order_eq (n : ℕ) (p : ℝ) :
    entropyOrder n p = Real.exp ((n:ℝ) * binaryH p) / Real.sqrt n := by
  rw [entropyOrder,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),binaryEntropy]
  have hh : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  congr 2; field_simp

theorem layer_asymptotic (hp : capRange p) (hn : 0 < n) (hk : 1 ≤ k)
    (hl : (k:ℝ) < n*p) (hu : n*p ≤ k+1) (hk' : 100*k ≤ 15*n) :
    p * entropyOrder n p ≤ 16 * hammingVolume n k ∧
    p * hammingVolume n k ≤ 4 * entropyOrder n p := by
  let l := n-k
  have hl' : 0 < l := by unfold l; omega
  have he : n = k+l := by unfold l; omega
  have hp' : p ≤ 0.15 := by linarith [(cap_interval hp).2.1]
  obtain ⟨hs,ht⟩ := entropy_shift hp.1 hp' hk hl hu
  let R := Real.exp ((n:ℝ)*binaryH (k/n))
  let H := Real.exp ((n:ℝ)*binaryH p)
  let q := Real.sqrt k * Real.sqrt l
  let N := Real.sqrt n
  have hN : 0 < N := by unfold N; positivity
  have hN' : N^2 = n := Real.sq_sqrt (by positivity)
  have hR : R ≤ H := Real.exp_le_exp.mpr (by linarith)
  have hH : p*H ≤ 2*R := by
    have h1 := Real.exp_le_exp.mpr ht
    rw [mul_sub, Real.exp_sub,Real.exp_log (div_pos (by norm_num) hp.1)] at h1
    have h2 : H / R ≤ 2 / p := h1
    have h3 := (div_le_div_iff₀ (show 0 < R by unfold R; positivity) hp.1).mp h2
    linarith
  have hq : q ≤ (n:ℝ) := by
    refine le_trans (b := N*N) ?_ (by nlinarith)
    unfold q N
    gcongr <;> omega
  have hq' : n*p/2 ≤ q := by
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h2 : (k:ℝ) ≤ l := by exact_mod_cast (show k ≤ l by unfold l; omega)
    have h3 : (k:ℝ) ≤ q := by
      calc
        (k:ℝ) = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ q := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (by positivity)
    linarith
  obtain ⟨hx,hy⟩ := choose_entropy hk hl' he
  obtain ⟨hc,hv,_⟩ := layer_compare n k hk'
  have hc' : (n.choose k:ℝ) ≤ hammingVolume n k := by exact_mod_cast hc
  have hv' : (hammingVolume n k:ℝ) ≤ 2 * n.choose k := by exact_mod_cast hv
  change N * R ≤ 8 * (n.choose k:ℝ) * q at hx
  change (n.choose k:ℝ) * q ≤ N * R at hy
  rw [entropy_order_eq]
  change p * (H/N) ≤ 16 * (hammingVolume n k:ℝ) ∧ p * (hammingVolume n k:ℝ) ≤ 4 * (H/N)
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ hN]
    apply le_of_mul_le_mul_left _ hN
    have hz := mul_le_mul hc' hq (show 0 ≤ q by unfold q; positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hH hN.le,hx,hz,
      congrArg (fun t => t * (hammingVolume n k:ℝ)) hN']
  · rw [← mul_div_assoc,le_div_iff₀ hN]
    apply le_of_mul_le_mul_left _ hN
    have hz := mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (n.choose k))
    have hb := mul_le_mul_of_nonneg_right hv' (mul_nonneg (Nat.cast_nonneg n) hp.1.le)
    linarith only [hz,hb,hy,mul_le_mul_of_nonneg_left hR hN.le,
      congrArg (fun t => t * (p * (hammingVolume n k:ℝ))) hN']

end NearCube
