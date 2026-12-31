-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FrameData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

private def quarterCoeff (r : ℕ) : ℝ :=
  Nat.choose (4*r) r

private def quarterNum (x : ℝ) : ℝ :=
  (4*x+1) * (4*x+2) * (4*x+3) * (4*x+4)

private def quarterDen (x : ℝ) : ℝ :=
  (x+1) * (3*x+1) * (3*x+2) * (3*x+3)

private lemma quarter_factorial (r : ℕ) :
    quarterCoeff r * (r.factorial : ℝ) * ((3*r).factorial : ℝ) =
      ((4*r).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial
    (show r ≤ 4*r by omega)
  rw [show 4*r-r = 3*r by omega] at h
  unfold quarterCoeff
  exact_mod_cast h

set_option maxHeartbeats 800000 in
private lemma quarter_recurrence (r : ℕ) :
    quarterCoeff (r+1) * quarterDen r =
      quarterCoeff r * quarterNum r := by
  have h := quarter_factorial (r+1)
  rw [show 3*(r+1) = 3*r+1+1+1 by omega,
      show 4*(r+1) = 4*r+1+1+1+1 by omega] at h
  rw [Nat.factorial_succ (3*r+1+1),
      Nat.factorial_succ (3*r+1),
      Nat.factorial_succ (3*r),
      Nat.factorial_succ (4*r+1+1+1),
      Nat.factorial_succ (4*r+1+1),
      Nat.factorial_succ (4*r+1),
      Nat.factorial_succ (4*r),
      Nat.factorial_succ r] at h
  push_cast at h
  rw [← quarter_factorial r] at h
  have hf : 0 < (r.factorial : ℝ) * ((3*r).factorial : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (3*r))
  apply mul_right_cancel₀ hf.ne'
  unfold quarterDen quarterNum
  linear_combination h

set_option maxHeartbeats 800000 in
private lemma quarter_polynomial (x : ℝ) (hx : 1000 ≤ x) :
    ((x+2)^2 * (941/100)) * quarterDen x ≤
      (x+1)^2 * quarterNum x := by
  obtain ⟨y, hy, hxy⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = 1000+y :=
    ⟨x-1000, sub_nonneg.mpr hx, by ring⟩
  rw [hxy]
  unfold quarterDen quarterNum
  apply sub_nonneg.mp
  ring_nf
  positivity

private lemma quarter_step (r : ℕ) (hr : 1000 ≤ r) :
    quarterCoeff r * (((r : ℝ)+2)^2 * (941/100)) ≤
      quarterCoeff (r+1) * ((r : ℝ)+1)^2 := by
  have hd : 0 < quarterDen r := by
    unfold quarterDen
    positivity
  have hc : 0 ≤ quarterCoeff r := by
    unfold quarterCoeff
    positivity
  have hr' : (1000 : ℝ) ≤ r := by exact_mod_cast hr
  have h := mul_le_mul_of_nonneg_left (quarter_polynomial r hr') hc
  refine le_of_mul_le_mul_right ?_ hd
  linear_combination h - ((r : ℝ)+1)^2 * quarter_recurrence r

private lemma quarter_bound (m : ℕ) (hm : 1000 ≤ m) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℕ, m ≤ r →
      ((r : ℝ)+1)^2 * (941/100 : ℝ)^r ≤ B * quarterCoeff r := by
  let B : ℝ := ((m : ℝ)+1)^2 * (941/100 : ℝ)^m
  have hB : 0 < B := by
    dsimp only [B]
    positivity
  refine ⟨B, hB, ?_⟩
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have hp : 1 ≤ Nat.choose (4*m) m := Nat.choose_pos (by omega)
    have hp' : (1 : ℝ) ≤ quarterCoeff m := by
      unfold quarterCoeff
      exact_mod_cast hp
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp' hB.le
  | succ r hr ih =>
    have hstep := mul_le_mul_of_nonneg_left
      (quarter_step r (hm.trans hr)) hB.le
    have hi := mul_le_mul_of_nonneg_right ih
      (show 0 ≤ ((r : ℝ)+2)^2 * (941/100) by positivity)
    have hp : 0 < ((r : ℝ)+1)^2 := by positivity
    refine le_of_mul_le_mul_right ?_ hp
    rw [Nat.cast_succ, pow_succ (941/100 : ℝ) r]
    linear_combination hi + hstep

set_option maxHeartbeats 800000 in
private lemma quarter_base :
    (2 : ℝ)^(97/30 : ℝ) ≤ 941/100 := by
  by_contra! h
  have hp := pow_le_pow_left₀
    (show (0 : ℝ) ≤ 941/100 by norm_num) h.le 30
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      show (97/30 : ℝ) * (↑(30 : ℕ) : ℝ) = (↑(97 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hp
  norm_num at hp

private lemma quarter_exponent (n r : ℕ) (hn : 3*n ≤ 16*r+19) :
    (2 : ℝ)^((606/1000 : ℝ)*n) ≤ 16 * (941/100 : ℝ)^r := by
  have hn' : 3*(n : ℝ) ≤ 16*(r : ℝ)+19 := by exact_mod_cast hn
  have hr : (0 : ℝ) ≤ r := by positivity
  calc
    (2 : ℝ)^((606/1000 : ℝ)*n)
        ≤ (2 : ℝ)^(((4 : ℕ) : ℝ) + (97/30 : ℝ)*(r : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          linarith only [hn', hr]
    _ = 16 * ((2 : ℝ)^(97/30 : ℝ))^r := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              Real.rpow_natCast,
              Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
    _ ≤ 16 * (941/100 : ℝ)^r := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) quarter_base r) (by norm_num)

private lemma quarter_choose_mono (d r : ℕ) (h : 4*r ≤ d) :
    quarterCoeff r ≤ (Nat.choose d r : ℝ) := by
  have hm : Nat.choose (4*r) r ≤ Nat.choose d r := by
    apply Nat.choose_le_choose
    exact h
  unfold quarterCoeff
  exact_mod_cast hm

set_option maxHeartbeats 800000 in
theorem quarter_growth : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ n → 3*n ≤ 4*d+3 →
    (d : ℝ) * (2 : ℝ)^((606/1000 : ℝ)*n) <
    (Nat.choose d ((d-1)/4) : ℝ) := by
  obtain ⟨B, hB, hbound⟩ := quarter_bound 1000 le_rfl
  obtain ⟨M, hM⟩ := exists_nat_gt (64 * B)
  filter_upwards [eventually_ge_atTop (8*(M+1001))] with n hn
  intro d hd hd'
  let r := (d-1)/4
  obtain ⟨hrd, hdr⟩ : 4*r ≤ d ∧ d ≤ 4*(r+1) := by
    dsimp only [r]
    omega
  have hr : 1000 ≤ r := by omega
  have hMr : M ≤ r := by omega
  have hn' : 3*n ≤ 16*r+19 := by omega
  have hMr' : (M : ℝ) ≤ r := by exact_mod_cast hMr
  have hBr : 64 * B < (r : ℝ)+1 := by
    linarith only [hM, hMr']
  have hdr' : (d : ℝ) ≤ 4*((r : ℝ)+1) := by exact_mod_cast hdr
  have he := quarter_exponent n r hn'
  have hc := quarter_choose_mono d r hrd
  change (d : ℝ) * (2 : ℝ)^((606/1000 : ℝ)*n) <
    (Nat.choose d r : ℝ)
  have hmain :
      B * ((d : ℝ) * (2 : ℝ)^((606/1000 : ℝ)*n)) <
        B * (Nat.choose d r : ℝ) := by
    calc
      B * ((d : ℝ) * (2 : ℝ)^((606/1000 : ℝ)*n))
          ≤ B * ((4*((r : ℝ)+1)) * (16*(941/100 : ℝ)^r)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hdr' he (by positivity) (by positivity)) hB.le
      _ = (64*B) * (((r : ℝ)+1) * (941/100 : ℝ)^r) := by ring
      _ < ((r : ℝ)+1) * (((r : ℝ)+1) * (941/100 : ℝ)^r) :=
            mul_lt_mul_of_pos_right hBr (by positivity)
      _ = ((r : ℝ)+1)^2 * (941/100 : ℝ)^r := by ring
      _ ≤ B * quarterCoeff r := hbound r hr
      _ ≤ B * (Nat.choose d r : ℝ) :=
            mul_le_mul_of_nonneg_left hc hB.le
  exact lt_of_not_ge fun h =>
    hmain.not_ge (mul_le_mul_of_nonneg_left h hB.le)

end NearCube
