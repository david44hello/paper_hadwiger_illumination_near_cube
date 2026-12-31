-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ColorRatio

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

theorem step_scale {e : ℕ} (h : s*j ≤ e) (b : ℕ) :
    (2:ℝ)^e * (colorStep s b)^j = colorCount (e-s*j) b j := by
  unfold colorStep colorCount
  rw [div_pow,← pow_mul (2:ℝ),← mul_div_assoc,div_eq_iff (by positivity)]
  calc
    _ = (2:ℝ)^(e-s*j+s*j) * ((3:ℝ)^b)^j := by rw [Nat.sub_add_cancel h]
    _ = _ := by rw [pow_add];ring

theorem dyadic_scale (m : ℕ) :
    (2:ℝ)^(Nat.log 2 (m+1)) ≤ (m:ℝ)+1 ∧
    (m:ℝ)+1 ≤ (2:ℝ)^(Nat.log 2 (m+1)+1) := by
  exact ⟨by exact_mod_cast Nat.pow_log_le_self 2 (by omega : m+1 ≠ 0),
    by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+1)).le⟩

theorem positive_ratio (hs : 0 < s) (hb : 0 < b) : 0 < blockRatio s b :=
  div_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) hs.ne'))
    (sub_pos.mpr (one_lt_pow₀ (by norm_num) hb.ne'))

theorem positive_step (s b : ℕ) : 0 < colorStep s b := by
  unfold colorStep
  positivity

end NearCube
