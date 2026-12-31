-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.EdgeChoice

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma proportional_end {e d c : ℝ} (he : 0 < e)
    (hd : 0 < d) (hc : 0 < c) (hs : e < d+c) :
    legalEnd e d c (2*e*d/(d+c)) := by
  have hpos : 0 < d+c := add_pos hd hc
  refine ⟨by positivity, ?_, ?_, Or.inl ?_⟩
  · apply (div_lt_iff₀ hpos).2
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  · intro h
    apply (le_div_iff₀ hpos).2
    rw [mul_comm d (d+c)]
    exact mul_le_mul_of_nonneg_right h hd.le
  · apply (div_lt_iff₀ hpos).2
    calc
      2*e*d = 2*d*e := by ring
      _ < 2*d*(d+c) := mul_lt_mul_of_pos_left hs (by positivity)

private lemma zero_depth_ends {e d : ℝ} (he : 0 < e) (he' : e ≤ 1/3)
    (hd' : d ≤ 1.5*e) (hs : e < d) :
    legalEnd e d 0 (1.997*e) ∧ legalEnd e 0 d (0.003*e) := by
  have hd : 0 < d := he.trans hs
  have hsp : 0 ≤ spare e 0 d := by
    rw [spare, if_pos hd]
    exact allowance_nonneg e 0 d le_rfl hd.le
  norm_num at hd'
  constructor
  · refine ⟨?_, ?_, fun _ => ?_, Or.inl ?_⟩ <;>
      norm_num <;> linarith
  · refine ⟨?_, ?_, fun _ => ?_, Or.inr ⟨?_, hsp⟩⟩ <;>
      norm_num <;> linarith

private lemma near_depth_ends {e d c : ℝ} (he : 0 < e) (he' : e ≤ 1/3)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hs : d+c ≤ e)
    (ht : allowance e d c ≤ 0.15*e) :
    legalEnd e d c (2*d-0.003*e) ∧
      legalEnd e c d (2*(e-d)+0.003*e) := by
  have ha : allowance e d c = e-d := by
    rw [allowance, if_neg (not_lt.mpr hs), max_eq_left hcd]
  rw [ha] at ht
  norm_num at ht
  have hlt : c < d := by linarith
  have hsp : c ≤ spare e c d := by
    rw [spare, if_pos hlt, allowance_symm e c d, ha]
    linarith
  constructor
  · refine ⟨?_, ?_, fun _ => ?_, Or.inl ?_⟩ <;>
      norm_num <;> linarith
  · refine ⟨?_, ?_, fun _ => ?_, Or.inr ⟨?_, hsp⟩⟩ <;>
      norm_num <;> linarith

private lemma ordered_reductions {e d c : ℝ} (he : 0 < e) (he' : e ≤ 1/3)
    (hc : 0 ≤ c) (hd' : d ≤ 1.5*e) (hcd : c ≤ d)
    (ht : allowance e d c ≤ 0.15*e) :
    ∃ A B : ℝ, A+B = 2*e ∧ legalEnd e d c A ∧ legalEnd e c d B := by
  by_cases hs : e < d+c
  · rcases eq_or_lt_of_le hc with hzero | hcpos
    · subst c
      rw [add_zero] at hs
      refine ⟨1.997*e, 0.003*e, ?_, zero_depth_ends he he' hd' hs⟩
      norm_num <;> ring
    · have hdpos : 0 < d := lt_of_lt_of_le hcpos hcd
      have hs' : e < c+d := by rwa [add_comm c d]
      refine ⟨2*e*d/(d+c), 2*e*c/(c+d), ?_,
        proportional_end he hdpos hcpos hs,
        proportional_end he hcpos hdpos hs'⟩
      rw [add_comm c d, ← add_div]
      apply (div_eq_iff (add_pos hdpos hcpos).ne').2
      ring
  · refine ⟨2*d-0.003*e, 2*(e-d)+0.003*e, ?_,
      near_depth_ends he he' hc hcd (le_of_not_gt hs) ht⟩
    ring

theorem select_reduction {e d c : ℝ} (he : 0 < e) (he' : e ≤ 1/3)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : d ≤ 1.5*e) (hc' : c ≤ 1.5*e)
    (ht : allowance e d c ≤ 0.15*e) :
    ∃ A, legalEnd e d c A ∧ legalEnd e c d (2*e-A) := by
  suffices h : ∃ A B : ℝ, A+B = 2*e ∧ legalEnd e d c A ∧ legalEnd e c d B by
    obtain ⟨A, B, hsum, hA, hB⟩ := h
    refine ⟨A, hA, ?_⟩
    rw [show 2*e-A = B by linarith only [hsum]]
    exact hB
  rcases le_total c d with hcd | hdc
  · exact ordered_reductions he he' hc hd' hcd ht
  · rw [allowance_symm e d c] at ht
    obtain ⟨B, A, hsum, hB, hA⟩ := ordered_reductions he he' hd hc' hdc ht
    exact ⟨A, B, (add_comm A B).trans hsum, hA, hB⟩

end NearCube
