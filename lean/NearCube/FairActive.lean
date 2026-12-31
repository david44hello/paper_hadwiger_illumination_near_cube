-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshBias

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

def signFloor (l L r : ℝ) := min (1/2) (Real.exp (-L) * (l*r) / 2)

theorem sign_floor_pos (hl : 0 < l) (L : ℝ) (hr : 0 < r) : 0 < signFloor l L r :=
  lt_min (by norm_num) (by positivity)

theorem fair_active (hN : 0 < N) (hl : 0 < l) (ht : t ∈ Icc l L)
    (hr : 0 < r) (hy : meshLevel y ≤ 1-r) (p : Bool) :
    signFloor l L r ≤ fairSide t y p := by
  have ht0 := hl.le.trans ht.1
  by_cases h : y.2.val = 0
  · rw [fair_side_zero hN ht0 h]; exact min_le_left _ _
  rw [fair_side_eq h]
  by_cases he : p = y.1
  · rw [he, side_true hN ht0]
    refine (min_le_left _ _).trans ?_
    have hm := mesh_level_mem hN y
    have hc := mismatch_chord ht0 hm
    linarith [hm.1,mul_nonneg (div_nonneg (Real.exp_pos (-t)).le
      (by norm_num : (0:ℝ) ≤ 2)) (sub_nonneg.mpr hm.2)]
  have h1 : p = (!y.1) := by cases h : y.1 <;> cases p <;> simp [h] at he ⊢
  rw [h1,side_false hN]
  exact (min_le_right _ _).trans (mismatch_lower hl ht.1 ht.2 hy hr)

theorem fair_fixed (hN : 0 < N) (ht : 0 ≤ t) (hy : meshLevel y = 1) (p : Bool) :
    fairSide t y p = if y.1 = p then 1 else 0 := by
  have h : y.2.val ≠ 0 := by
    intro he
    simp [meshLevel,he] at hy
  rw [fair_side_eq h]
  split
  · rename_i he
    rw [← he,side_true hN ht,hy]
    simp [mismatch]
  rename_i he
  have h1 : p = (!y.1) := by cases h : y.1 <;> cases p <;> simp [h] at he ⊢
  rw [h1,side_false hN,hy]
  simp [mismatch]

end NearCube
