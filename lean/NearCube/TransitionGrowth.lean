-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem transition_growth : ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, 8*n < 2^r ∧ 100*(4*r+1)^2 ≤ n := by
  have hlarge (t : ℕ) (ht : 32 ≤ t) : 100*(4*(t+4)+1)^2 ≤ 2^t := by
    induction t,ht using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      rw [pow_succ (2:ℕ)]
      nlinarith
  filter_upwards [eventually_ge_atTop (2^32:ℕ)] with n hn
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  refine ⟨Nat.log 2 n + 4,?_,(hlarge _ ht).trans (Nat.pow_log_le_self 2 (by omega))⟩
  rw [pow_add]
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ] at hp
  omega

theorem transition_exp : ∀ᶠ n : ℕ in atTop,
    2*(n:ℝ) ≤ (2:ℝ)^((605/1000:ℝ)*n) ∧
      (2:ℝ)^((605/1000:ℝ)*n) ≤ (2:ℝ)^((606/1000:ℝ)*n) := by
  have hl : Tendsto (fun n : ℕ => (n:ℝ)^1 / ((2:ℝ)^(605/1000:ℝ))^n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt _ (Real.one_lt_rpow (by norm_num) (by norm_num))
  filter_upwards [hl.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn
  rw [pow_one,div_lt_iff₀ (by positivity),← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at hn
  refine ⟨by linarith,Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end NearCube
