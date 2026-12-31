-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ZeroThreshold
public import NearCube.BallGrowth

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S D : Finset (Word m)} {w u : Word m} {f : Word m → ℝ}

def centerCap (m : ℕ) : ℝ := 5*((m:ℝ)+1)^4

def outsideFour (S : Finset (Word m)) (w : Word m) :=
  S.filter (fun u => 5 ≤ hammingDist u w)

def nearLoss (f : Word m → ℝ) (S : Finset (Word m)) (w : Word m) :=
  ∑ u ∈ S, if hammingDist u w ≤ 4 then f u else 0

theorem center_cap_pos (m : ℕ) : 0 < centerCap m := by unfold centerCap; positivity

theorem near_loss_nonneg (hf : ∀ u, 0 ≤ f u) (S : Finset (Word m)) (w : Word m) :
    0 ≤ nearLoss f S w :=
  Finset.sum_nonneg fun u _ => by split;exact hf _;exact le_rfl

theorem near_size (S : Finset (Word m)) (w : Word m) :
    ((S.filter (fun u => hammingDist u w ≤ 4)).card:ℝ) ≤ centerCap m := by
  have hh := Finset.card_le_card (Finset.filter_subset_filter (fun u => hammingDist u w ≤ 4)
    (Finset.subset_univ S))
  rw [hamming_layers] at hh
  unfold centerCap
  exact_mod_cast hh.trans (polynomial_volume m 4)

theorem near_loss_le (hf : ∀ u, f u ≤ 1) (S : Finset (Word m)) (w : Word m) :
    nearLoss f S w ≤ centerCap m := by
  rw [nearLoss,← Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum (fun u _ => hf u)) ?_
  simpa using near_size S w

theorem near_loss_identity (f : Word m → ℝ) (S : Finset (Word m)) (w : Word m) :
    (∑ u ∈ outsideFour S w, f u) = (∑ u ∈ S, f u) - nearLoss f S w := by
  rw [eq_sub_iff_add_eq,outsideFour,Finset.sum_filter,nearLoss,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> first | omega | simp

theorem near_loss_sum (hf : ∀ u, 0 ≤ f u) (S : Finset (Word m)) :
    (∑ w ∈ S, nearLoss f S w) ≤ centerCap m * ∑ u ∈ S, f u := by
  rw [Finset.mul_sum]
  unfold nearLoss
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => ?_
  simp only [hammingDist_comm u]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (near_size S u) (hf _)

end NearCube
