-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeDensity
public import NearCube.CodeRoundLimit
public import NearCube.CodeBounds

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m h a q k : ℕ} {S U : Finset (Word m)} {F : Set (Euc m)}
  {G : Finset (Word m) → Prop}

theorem edge_uniform (kp : kabatianskyPanchenko) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (G : Finset (Word m) → Prop) (a : ℕ), CodingFamily G a →
      |edgeCorrection G a - ((a/m:ℕ):ℝ)| ≤ ε * ((a/m:ℕ):ℝ) := by
  let δ := min 1 (ε/2)
  have hd : 0 < δ := lt_min one_pos (half_pos he)
  have hd' : δ ≤ 1 := min_le_left _ _
  have hde : 2 * δ ≤ ε := by linarith [show δ ≤ ε/2 from min_le_right _ _]
  obtain ⟨b,hb⟩ := exists_nat_gt (2/δ)
  filter_upwards [density_window kp hd,eventually_ge_atTop (4*b+3)] with m hw hm
  intro G a hg
  have hm' : 3 ≤ m := by omega
  have hf : 0 ≤ ((a/m:ℕ):ℝ) := Nat.cast_nonneg _
  by_cases h : a < (m+1)^2/4
  · have hx : (edgeMaximum G:ℝ)+a = (2:ℝ)^m + ((a/m:ℕ):ℝ) :=
      by exact_mod_cast edge_exact hm' hg (Or.inr h)
    rw [edgeCorrection,hx]
    rw [show (2:ℝ)^m + ((a/m:ℕ):ℝ) - (2:ℝ)^m - ((a/m:ℕ):ℝ) = 0 by ring,abs_zero]
    exact mul_nonneg he.le hf
  have hbig : 2 ≤ δ * ((a/m:ℕ):ℝ) := by
    have hbf : b ≤ a/m := (show b ≤ m/4 by omega).trans (floor_grows (le_of_not_gt h) (by omega))
    have hbf' : (b:ℝ) ≤ ((a/m:ℕ):ℝ) := by exact_mod_cast hbf
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (hb.le.trans hbf')
  have hl := density_floor_lower (by omega : 0 < m) hd hd' hg.bound
    (A := codeSize (m-1)) (by simpa using hw.1)
  have hu := density_floor_upper (by omega : 0 < m) (by positivity : 0 < (2:ℕ)^(m-1))
    hd hd' hbig (K := coverSize (m-1)) (by simpa using hw.2)
  obtain ⟨h1,h2,_⟩ := edge_sandwich hm' hg
  have h1' : (2:ℝ)^m + ((min (a/m) (codeSize (m-1)):ℕ):ℝ) ≤ (edgeMaximum G:ℝ) + a :=
    by exact_mod_cast h1
  have h2' : (edgeMaximum G:ℝ) + a ≤ (2:ℝ)^m + ((a * coverSize (m-1) / 2^(m-1):ℕ):ℝ) :=
    by exact_mod_cast h2
  rw [edgeCorrection,abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hde hf]

end NearCube
