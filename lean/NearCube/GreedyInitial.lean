-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GreedyRisk
public import NearCube.RateGrid

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

variable {w u : Word m} {S : Finset (Word m)} {h c β : ℝ}

variable {G : Finset (Fin m → Mesh N)} {C : Finset (Word m)}

theorem center_cap_bound (hm : 1 ≤ m) :
    centerCap m + 2 * (m:ℝ) * Real.log m * (2 * centerCap m) ≤ 500 * (m:ℝ)^6 := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 < (m:ℝ) := zero_lt_one.trans_le hp
  have hh : centerCap m ≤ 80 * (m:ℝ)^4 := by
    unfold centerCap
    calc
      _ ≤ 5*(2*(m:ℝ))^4 := by gcongr;linarith
      _ = _ := by ring
  have hu : Real.log m ≤ (m:ℝ) := by linarith [Real.log_le_sub_one_of_pos hn]
  have he : (m:ℝ)^4 ≤ (m:ℝ)^6 := pow_le_pow_right₀ hp (by norm_num)
  have hd := center_cap_pos m
  have ht : 2 * (m:ℝ) * Real.log m * (2 * centerCap m) ≤
      2 * (m:ℝ) * m * (2 * (80 * (m:ℝ)^4)) := by gcongr
  linarith

theorem risk_bound {f : Word m → ℝ} (hm : 1 ≤ m) (hf : ∀ u, f u ≤ 1)
    (hs : 500*(m:ℝ)^6 ≤ ∑ w ∈ S, f w) (u : Word m) :
    centerRisk f (outsideFour S u) ≤ Real.exp (-(2*m*Real.log m)) := by
  rw [centerRisk,near_loss_identity,Real.exp_le_exp,neg_le_neg_iff,
    le_div_iff₀ (mul_pos (by norm_num) (center_cap_pos m))]
  linarith [near_loss_le hf S u,center_cap_bound hm]

theorem risk_small (hm : 11 ≤ m) (G : Finset (Fin m → Mesh (4*m)))
    (f : (Fin m → Mesh (4*m)) → Word m → ℝ) (hf : ∀ Y u, f Y u ≤ 1)
    (hs : ∀ Y ∈ G, 500*(m:ℝ)^6 ≤ ∑ w ∈ S, f Y w) (u : Word m) :
    (∑ Y ∈ G, centerRisk (f Y) (outsideFour S u)) < 1 := by
  apply lt_of_le_of_lt (Finset.sum_le_sum (fun Y hy =>
    risk_bound (by omega : 1 ≤ m) (hf Y) (hs Y hy) u))
  rw [Finset.sum_const,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
  exact full_grid_size hm G

end NearCube
