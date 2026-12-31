-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.StirlingBounds
public import NearCube.EntropyShift

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n k l : ℕ}

def scaleFactor (n : ℕ) : ℝ := ((n:ℝ)/Real.exp 1)^n

theorem entropy_factor (hk : 0 < k) (hl : 0 < l) (hn : n = k+l) :
    scaleFactor n = Real.exp ((n:ℝ) * binaryH (k/n)) * scaleFactor k * scaleFactor l := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (n:ℝ) = k + (l:ℝ) := by exact_mod_cast hn
  have hr : 1 - (k:ℝ)/n = l/n := by field_simp; linarith
  have ht (i : ℕ) (hi : 0 < i) :
      Real.log (scaleFactor i) = (i:ℝ)*(Real.log i - 1) := by
    rw [scaleFactor,Real.log_pow,Real.log_div (by positivity) (by positivity),Real.log_exp]
  have hp (i : ℕ) (hi : 0 < i) : 0 < scaleFactor i := by unfold scaleFactor; positivity
  have hh : 0 < n := by omega
  apply (Real.log_injOn_pos (hp n hh) (mul_pos (mul_pos (Real.exp_pos _) (hp k hk)) (hp l hl)))
  rw [Real.log_mul (by have := hp k hk; positivity) (hp l hl).ne',
    Real.log_mul (Real.exp_pos _).ne' (hp k hk).ne',Real.log_exp,ht k hk,ht l hl,ht n hh,
    binaryH,hr,Real.log_div (by positivity) hn'.ne',Real.log_div (by positivity) hn'.ne']
  have h1 : (n:ℝ)*((k:ℝ)/n) = k := mul_div_cancel₀ _ hn'.ne'
  have h2 : (n:ℝ)*((l:ℝ)/n) = l := mul_div_cancel₀ _ hn'.ne'
  rw [mul_sub (n:ℝ) (-_ * _),← mul_assoc (n:ℝ) (-_),mul_neg,h1,← mul_assoc (n:ℝ) (_/_),h2]
  rw [he]
  ring

theorem choose_entropy (hk : 0 < k) (hl : 0 < l) (hn : n = k+l) :
    let R := Real.exp ((n:ℝ) * binaryH (k/n))
    let q := Real.sqrt k * Real.sqrt l
    Real.sqrt n * R ≤ 8 * (n.choose k:ℝ) * q ∧
      (n.choose k:ℝ) * q ≤ Real.sqrt n * R := by
  have hn' : 0 < n := by omega
  intro R q
  have hfac : (n.choose k:ℝ) * k.factorial * l.factorial = n.factorial := by
    have ht := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
    rw [show n-k = l by omega] at ht
    exact_mod_cast ht
  have h0 : 0 < scaleFactor k * scaleFactor l := by unfold scaleFactor; positivity
  obtain ⟨hnl,hnu⟩ := stirling_bounds hn'
  change 2 * Real.sqrt n * scaleFactor n ≤ _ at hnl
  change _ ≤ 4 * Real.sqrt n * scaleFactor n at hnu
  rw [entropy_factor hk hl hn,← hfac] at hnl hnu
  obtain ⟨hkl,hku⟩ := stirling_bounds hk
  obtain ⟨hll,hlu⟩ := stirling_bounds hl
  have ha := mul_le_mul_of_nonneg_left
    (mul_le_mul hku hlu (by positivity) (by positivity))
    (Nat.cast_nonneg (α := ℝ) (n.choose k))
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul hkl hll (by positivity) (by positivity))
    (Nat.cast_nonneg (α := ℝ) (n.choose k))
  constructor
  · apply le_of_mul_le_mul_right _ h0
    unfold R q
    unfold scaleFactor at *
    linarith only [hnl,ha]
  · apply le_of_mul_le_mul_right _ h0
    unfold R q
    unfold scaleFactor at *
    linarith only [hnu,hb]

end NearCube
