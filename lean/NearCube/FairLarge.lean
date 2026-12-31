-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FairMean

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

theorem cell_mean_upper (hN : 0 < N) (hL : 0 < L) (hb : 0 < b)
    (hmesh : (1:ℝ)/N ≤ b/4) (hp : Real.exp (-L*(b/4)) ≤ tiltZ L * (b/2))
    (y : Mesh N) : cellMean L y ≤ b := by
  have hn := mesh_pos hL.le
  calc
    cellMean L y ≤ ∑ v, (fairTilt L y v * (b/2) + meshBase L v * (b/2)) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have ht := fair_tilt_nonneg hL.le y v
      have hv := mesh_base_nonneg hL.le v
      rcases le_total (cellError y v) (b/2) with h|h
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h ht) (by positivity)
      apply le_add_of_nonneg_of_le (by positivity)
      rcases ht.eq_or_lt with h0|h0
      · rw [← h0,zero_mul]; positivity
      refine (mul_le_of_le_one_right ht (fair_error hN (fair_allows h0))).trans ?_
      apply (mul_le_mul_iff_right₀ hn).mp
      refine (fair_tilt_upper hN hL.le y v).trans ?_
      have he : Real.exp (-L*(cellError y v - 1/N)) ≤ tiltZ L * (b/2) :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith : b/4 ≤ cellError y v - 1/N)
          (neg_nonpos.mpr hL.le))).trans hp
      exact (mul_le_mul_of_nonneg_right he hv).trans_eq (by ring)
    _ = b := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
        fair_tilt_sum hN hL.le,mesh_base_sum hN hL.le]
      ring

theorem fair_choose (hN : 0 < N) (hl : 0 < l) (hlL : l ≤ L) (hb : 0 < b)
    (hmesh : (1:ℝ)/N ≤ b/4) (hp : Real.exp (-L*(b/4)) ≤ tiltZ L * (b/2))
    (Y : Fin m → Mesh N) :
    ∃ t ∈ Icc l L, totalMean t Y ≤ b*m ∧ (t = l ∨ totalMean t Y = b*m) := by
  by_cases h : totalMean l Y ≤ b*m
  · exact ⟨l,left_mem_Icc.mpr hlL,h,Or.inl rfl⟩
  have hL := hl.trans_le hlL
  have hh : totalMean L Y ≤ b*m := by
    simpa [totalMean,mul_comm b] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => cell_mean_upper hN hL hb hmesh hp (Y i))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hlL
    ((total_mean_continuous Y).mono (fun _ hu => hl.le.trans hu.1))
    (show b*m ∈ Icc (totalMean L Y) (totalMean l Y) from ⟨hh,le_of_not_ge h⟩)
  exact ⟨t,ht,he.le,Or.inr he⟩

end NearCube
