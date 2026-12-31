-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.QuarterGrowth

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem sixteenth_growth : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ n → 15*n ≤ 16*d+15 →
    (d : ℝ) * (2 : ℝ)^((7205/10000 : ℝ)*n) <
    (Nat.choose d ((d-1)/4) : ℝ) := by
  have ht : Tendsto (fun n : ℕ => 6*n/5) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id
  filter_upwards [ht.eventually quarter_growth, eventually_ge_atTop (1000:ℕ)] with n h hn
  intro d hd hd'
  have hh := h d (by omega) (by omega)
  apply lt_of_le_of_lt _ hh
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have he : 7205*n ≤ 6060*(6*n/5) := by omega
  have he' : 7205*(n:ℝ) ≤ 6060*((6*n/5:ℕ):ℝ) := by exact_mod_cast he
  linarith

end NearCube
