-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrimFirst

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {w : Fin n → ℝ} {μ ν δ q p u : ℝ} {P L : Sample n}

theorem trim_mean_bound (h : CapLayer n r p δ u) (hl : L ⊆ P)
    (hO : 3*n ≤ 4*(P \ L).card) (hμ : sampleSum w P = P.card * μ)
    (hν : sampleSum w (P \ L) = (P \ L).card * ν) (hu : μ ≤ 1)
    (hc : u * sampleSum (fun i => 1-w i) L ≤ δ/4) :
    3 * (r:ℝ) * (1-μ) ≤ 3 * (r:ℝ) * (1-ν) + δ := by
  let N := ((P \ L).card : ℝ)
  have h1 : (3:ℝ)*n ≤ 4*N := by unfold N; exact_mod_cast hO
  have hr := h.hr
  have hn := h.hn
  have h2 : 0 < N := by
    have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    linarith
  have h3 : N + L.card = P.card := by
    unfold N
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hl
  have h4 : N*ν + sampleSum w L = P.card * μ := by
    rw [← hμ]
    change (P \ L).card * ν + sampleSum w L = _
    rw [← hν]
    exact Finset.sum_sdiff hl
  have he : N*(1-ν) + sampleSum (fun i => 1-w i) L = P.card*(1-μ) := by
    rw [sampleSum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    unfold sampleSum at h4
    linarith only [h3,h4]
  have hl' : N ≤ P.card := by linarith [Nat.cast_nonneg (α := ℝ) L.card]
  have hh := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)
  rw [← mul_assoc,mul_comm (n:ℝ),h.ratio] at hh
  apply le_of_mul_le_mul_left _ h2
  linarith only [mul_le_mul_of_nonneg_right h1 h.hδ.le,hh,
    congrArg (fun x : ℝ => x*r) he,
    mul_le_mul_of_nonneg_right hl' (mul_nonneg (Nat.cast_nonneg r) (sub_nonneg.mpr hu))]

theorem trim_low_bound (h : CapLayer n r p δ u)
    (hq : 0 < q) (hl : 1024*q ≤ L.card*u)
    (ht : ∀ i ∈ L, ∀ j ∈ P \ L, w i ≤ w j)
    (hc : u * sampleSum (fun i => 1-w i) L ≤ δ/4) :
    ∀ i ∈ P \ L, 1-w i ≤ δ/(4096*q) := by
  intro i hi
  by_cases hh : 0 ≤ 1-w i
  · have h1 : L.card * (1-w i) ≤ sampleSum (fun i => 1-w i) L := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj => sub_le_sub_left (ht j hj i hi) _
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right hl hh,
      mul_le_mul_of_nonneg_left h1 h.hu.le,hc]
  · exact (not_le.mp hh).le.trans (div_nonneg h.hδ.le (by positivity))

end NearCube
