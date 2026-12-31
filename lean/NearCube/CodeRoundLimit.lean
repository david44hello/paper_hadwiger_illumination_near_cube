-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m a A K N : ℕ} {δ : ℝ}

theorem density_floor_lower (hm : 0 < m) (hd : 0 < δ) (hd' : δ ≤ 1) (ha : a ≤ N)
    (hA : (1-δ)*N ≤ (m:ℝ)*A) :
    (1-δ) * ((a/m:ℕ) : ℝ) ≤ (min (a/m) A : ℕ) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hf : (m:ℝ)*((a/m:ℕ):ℝ) ≤ N :=
    by exact_mod_cast (Nat.mul_div_le a m).trans ha
  rw [Nat.cast_min]
  refine le_min ?_ ?_
  · nlinarith [(Nat.cast_nonneg (α := ℝ) (a/m))]
  apply le_of_mul_le_mul_left _ hp
  nlinarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ 1-δ by linarith)]

theorem density_floor_upper (hm : 0 < m) (hn : 0 < N) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hf : 2 ≤ δ * ((a/m:ℕ):ℝ)) (hK : (m:ℝ)*K ≤ (1+δ)*N) :
    ((a*K/N:ℕ):ℝ) ≤ (1+2*δ) * ((a/m:ℕ) : ℝ) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have h0 : (N:ℝ) * ((a*K/N:ℕ):ℝ) ≤ (a:ℝ)*K := by exact_mod_cast Nat.mul_div_le (a*K) N
  have h1 : (a:ℝ) ≤ (m:ℝ) * (((a/m:ℕ):ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ a hm).le
  have h2 : ((a*K/N:ℕ):ℝ) ≤ (((a/m:ℕ):ℝ)+1) * (1+δ) := by
    apply le_of_mul_le_mul_left _ hN
    calc
      _ ≤ (a:ℝ)*K := h0
      _ ≤ (m:ℝ) * (((a/m:ℕ):ℝ)+1) * K :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (((a/m:ℕ):ℝ)+1) * (m*K:ℝ) := by ring
      _ ≤ (((a/m:ℕ):ℝ)+1) * ((1+δ)*N) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
      _ = _ := by ring
  nlinarith

theorem floor_grows (h : (m+1)^2/4 ≤ a) (hm : 0 < m) : m/4 ≤ a/m := by
  apply (Nat.le_div_iff_mul_le hm).mpr
  have h1 : m/4*4 ≤ m := Nat.div_mul_le_self _ _
  have h2 : (m+1)^2 ≤ 4*a + 3 := by omega
  nlinarith [Nat.mul_le_mul_right m h1]

end NearCube
