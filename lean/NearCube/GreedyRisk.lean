-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GreedyLoss

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S D : Finset (Word m)} {w u : Word m} {f : Word m → ℝ}

def centerRisk (f : Word m → ℝ) (S : Finset (Word m)) :=
  Real.exp (-((∑ u ∈ S, f u)/(2*centerCap m)))

theorem small_exp_upper {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    Real.exp x ≤ 1 + 2*x := by
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg hx]))).2
  nlinarith

theorem center_risk_step (hf : ∀ u, f u ∈ Icc (0:ℝ) 1) (S : Finset (Word m)) (w : Word m) :
    (1-f w) * centerRisk f (outsideFour S w) ≤
    (1 + nearLoss f S w / centerCap m - f w) * centerRisk f S := by
  have hp := center_cap_pos m
  have hn := near_loss_nonneg (fun u => (hf u).1) S w
  have hu := near_loss_le (fun u => (hf u).2) S w
  have h1 := small_exp_upper (show 0 ≤ nearLoss f S w/(2*centerCap m) by positivity)
    ((div_le_one (by positivity)).mpr (by linarith))
  have he : centerRisk f (outsideFour S w) =
      Real.exp (nearLoss f S w/(2*centerCap m)) * centerRisk f S := by
    rw [centerRisk,centerRisk,near_loss_identity,← Real.exp_add]
    congr 1;ring
  rw [he,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (hf w).2)).trans ?_
  rw [show 2 * (nearLoss f S w/(2*centerCap m)) = nearLoss f S w/centerCap m by ring]
  have hd : 0 ≤ nearLoss f S w/centerCap m := by positivity
  nlinarith [(hf w).1]

theorem center_risk_average (hf : ∀ u, f u ∈ Icc (0:ℝ) 1) (S : Finset (Word m)) :
    (∑ w ∈ S, (1-f w) * centerRisk f (outsideFour S w)) ≤
      ∑ _w ∈ S, centerRisk f S := by
  apply (Finset.sum_le_sum (fun w _ => center_risk_step hf S w)).trans
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_div,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hl := near_loss_sum (fun u => (hf u).1) S
  have h : (∑ w ∈ S, nearLoss f S w) / centerCap m ≤ ∑ u ∈ S, f u :=
    (div_le_iff₀ (center_cap_pos m)).mpr (by rwa [mul_comm])
  linarith

end NearCube
