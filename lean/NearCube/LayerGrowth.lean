-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.BallGrowth

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

private lemma choose_step (m i : ℕ) (hi : i < m) :
    m.choose (i+1) * (i+1) = m.choose i * (m-i) := by
  have hp : 0 < i.factorial * (m-(i+1)).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hf : (m-i).factorial = (m-i) * (m-(i+1)).factorial := by
    rw [show m-i = m-(i+1)+1 by omega, Nat.factorial_succ]
  refine mul_right_cancel₀ hp.ne' ?_
  calc
    _ = m.choose (i+1) * (i+1).factorial * (m-(i+1)).factorial := by
      rw [Nat.factorial_succ]
      ring
    _ = m.factorial :=
      Nat.choose_mul_factorial_mul_factorial (show i+1 ≤ m by omega)
    _ = m.choose i * i.factorial * (m-i).factorial :=
      (Nat.choose_mul_factorial_mul_factorial (show i ≤ m by omega)).symm
    _ = _ := by
      rw [hf]
      ring

private lemma choose_extend {m k d r : ℕ} (hk : k ≤ r)
    (hd : m + r ≤ d + k) :
    m.choose k ≤ d.choose r := by
  have hdiag (u : ℕ) : m.choose k ≤ (m+u).choose (k+u) := by
    induction u with
    | zero => exact le_rfl
    | succ u ih =>
      change m.choose k ≤ (m+u+1).choose (k+u+1)
      rw [Nat.choose_succ_succ]
      omega
  have hmono (s : ℕ) : Monotone (fun x : ℕ => x.choose s) := by
    apply monotone_nat_of_le_succ
    intro x
    change x.choose s ≤ (x+1).choose s
    cases s with
    | zero => simp
    | succ s =>
      rw [Nat.choose_succ_succ]
      first | exact Nat.le_add_left _ _ | exact Nat.le_add_right _ _
  have h : m.choose k ≤ (m+(r-k)).choose r := by
    simpa only [Nat.add_sub_of_le hk] using hdiag (r-k)
  exact h.trans (hmono r (show m+(r-k) ≤ d by omega))

private lemma weighted_peak (a b m k : ℕ) (hb : 0 < b)
    (hk : k ≤ m) (he : a*m = (a+b)*k) :
    (a+b)^m ≤ (m+1) * (a^k * b^(m-k) * m.choose k) := by
  let F : ℕ → ℕ := fun i => a^i * b^(m-i) * m.choose i
  have hratio (i : ℕ) (hi : i < m) :
      F (i+1) * (b*(i+1)) = F i * (a*(m-i)) := by
    have hp : b^(m-i) = b^(m-(i+1)) * b := by
      rw [show m-i = m-(i+1)+1 by omega, pow_succ]
    dsimp only [F]
    rw [pow_succ a i, hp]
    calc
      _ = (a^i * a * b^(m-(i+1)) * b) *
          (m.choose (i+1) * (i+1)) := by ring
      _ = _ := by
        rw [choose_step m i hi]
        ring
  have hsplit (i : ℕ) (hi : i ≤ m) :
      a*(m-i) + a*i = (a+b)*k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hi, he]
  have hleft (i : ℕ) (hi : i < k) : F i ≤ F (i+1) := by
    have him : i < m := lt_of_lt_of_le hi hk
    refine Nat.le_of_mul_le_mul_right ?_
      (show 0 < b*(i+1) by positivity)
    rw [hratio i him]
    apply Nat.mul_le_mul_left
    have hs := hsplit i him.le
    have ht := Nat.mul_le_mul_left (a+b) (show i+1 ≤ k by omega)
    rw [Nat.add_mul a b (i+1), Nat.mul_succ a i] at ht
    omega
  have hright (i : ℕ) (hi : k ≤ i) (him : i < m) :
      F (i+1) ≤ F i := by
    refine Nat.le_of_mul_le_mul_right ?_
      (show 0 < b*(i+1) by positivity)
    rw [hratio i him]
    apply Nat.mul_le_mul_left
    have hs := hsplit i him.le
    have ht := Nat.mul_le_mul_left (a+b) hi
    rw [Nat.add_mul a b i] at ht
    have hu : b * i ≤ b * (i+1) := Nat.mul_le_mul_left b (Nat.le_succ i)
    omega
  have hpeak (i : ℕ) (hi : i ≤ m) : F i ≤ F k := by
    rcases le_total i k with hik | hki
    · have aux : ∀ j, i ≤ j → j ≤ k → F i ≤ F j := by
        intro j hij
        induction j, hij using Nat.le_induction with
        | base =>
          intro _
          exact le_rfl
        | succ j hj ih =>
          intro hjk
          exact (ih (by omega)).trans (hleft j (by omega))
      exact aux k hik le_rfl
    · have aux : ∀ j, k ≤ j → j ≤ m → F j ≤ F k := by
        intro j hkj
        induction j, hkj using Nat.le_induction with
        | base =>
          intro _
          exact le_rfl
        | succ j hj ih =>
          intro hjm
          exact (hright j hj (by omega)).trans (ih (by omega))
      exact aux i hki hi
  calc
    (a+b)^m = ∑ i ∈ Finset.range (m+1), F i := by
      simpa only [F, Nat.cast_id] using (add_pow a b m)
    _ ≤ ∑ _i ∈ Finset.range (m+1), F k := by
      apply Finset.sum_le_sum
      intro i hi
      exact hpeak i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = (m+1) * F k := by
      simp [nsmul_eq_mul]
    _ = _ := rfl

private lemma block_bound (a b k c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hk : k ≤ 140) (he : a*140 = (a+b)*k)
    (hbase : 2^c * (a^k * b^(140-k)) ≤ (a+b)^140) (t : ℕ) :
    2^(c*t) ≤ (140*t+1) * (140*t).choose (k*t) := by
  have hp : 0 < a^(k*t) * b^(140*t-k*t) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hp
  calc
    _ = (2^c * (a^k * b^(140-k)))^t := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.sub_mul]
    _ ≤ ((a+b)^140)^t := Nat.pow_le_pow_left hbase t
    _ = (a+b)^(140*t) := (pow_mul _ _ _).symm
    _ ≤ (140*t+1) *
        (a^(k*t) * b^(140*t-k*t) * (140*t).choose (k*t)) := by
      refine weighted_peak a b (140*t) (k*t) hb
        (Nat.mul_le_mul_right t hk) ?_
      rw [← Nat.mul_assoc, he, Nat.mul_assoc]
    _ = _ := by ring

private lemma block_fifteen (t : ℕ) :
    2^(85*t) ≤ (140*t+1) * (140*t).choose (21*t) := by
  exact block_bound 3 17 21 85 (by decide) (by decide)
    (by decide) (by decide) (by decide) t

private lemma block_twenty (t : ℕ) :
    2^(101*t) ≤ (140*t+1) * (140*t).choose (28*t) := by
  exact block_bound 1 4 28 101 (by decide) (by decide)
    (by decide) (by decide) (by decide) t

private lemma absorb_layer_factors (a : ℝ) (b : ℕ)
    (hab : a < (b : ℝ)/1000) :
    ∀ᶠ n : ℕ in atTop,
      2 * (2 : ℝ)^(a*n) * hammingVolume n 5 * (n-1 : ℕ) *
        ((n : ℝ)+1) < (2 : ℝ)^(((b : ℝ)/1000)*n) := by
  obtain ⟨u, hau, hub⟩ := exists_between hab
  obtain ⟨v, huv, hvb⟩ := exists_between hub
  filter_upwards [absorb_volume hau 5, absorb_volume huv 1,
    absorb_volume hvb 1] with n h₁ h₂ h₃
  have hvol : (hammingVolume n 1 : ℝ) = (n : ℝ)+1 := by
    have hnat : hammingVolume n 1 = n+1 := by
      unfold hammingVolume
      rw [Finset.sum_range_succ]
      simp [add_comm]
    exact_mod_cast hnat
  have hn : ((n-1 : ℕ) : ℝ) ≤ (n : ℝ)+1 := by
    exact_mod_cast (show n-1 ≤ n+1 by omega)
  rw [hvol, mul_assoc (2 : ℝ)] at h₂ h₃
  calc
    _ ≤ (2 : ℝ)^(u*n) * ((n : ℝ)+1) * ((n : ℝ)+1) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h₁ hn (by positivity) (by positivity)) (by positivity)
    _ ≤ (2 : ℝ)^(v*n) * ((n : ℝ)+1) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hp : 0 < (2 : ℝ)^(v*n) := by positivity
      linarith only [h₂, hp]
    _ < (2 : ℝ)^(((b : ℝ)/1000)*n) := by
      have hp : 0 < (2 : ℝ)^(((b : ℝ)/1000)*n) := by positivity
      linarith only [h₃, hp]

private lemma finish_layer (a : ℝ) (b c n t k r : ℕ)
    (hsmall : 2 * (2 : ℝ)^(a*n) * hammingVolume n 5 * (n-1 : ℕ) *
      ((n : ℝ)+1) < (2 : ℝ)^(((b : ℝ)/1000)*n))
    (hnum : b*n ≤ 1000*(c*t))
    (ht : 140*t ≤ n)
    (hk : k*t ≤ r)
    (hd : 140*t + r ≤ n-1 + k*t)
    (hbig : 2^(c*t) ≤ (140*t+1) * (140*t).choose (k*t)) :
    2 * (2 : ℝ)^(a*n) * hammingVolume n 5 * (n-1 : ℕ) <
      (Nat.choose (n-1) r : ℝ) := by
  have hexp : (b : ℝ)/1000 * n ≤ ((c*t : ℕ) : ℝ) := by
    have hh : (b : ℝ)*n ≤ 1000*((c*t : ℕ) : ℝ) := by
      exact_mod_cast hnum
    linarith only [hh]
  have hchoose : (140*t).choose (k*t) ≤ (n-1).choose r :=
    choose_extend hk hd
  have hnat : 2^(c*t) ≤ (n+1) * (n-1).choose r :=
    hbig.trans (Nat.mul_le_mul (Nat.add_le_add_right ht 1) hchoose)
  have hbound : (2 : ℝ)^(((b : ℝ)/1000)*n) ≤
      ((n : ℝ)+1) * (Nat.choose (n-1) r : ℝ) := by
    refine (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) hexp).trans ?_
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  by_contra! h
  have hlt := hsmall.trans_le hbound
  apply (not_lt_of_ge ?_) hlt
  rw [mul_comm ((n : ℝ)+1)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem structure_growth_strong : ∀ᶠ n : ℕ in atTop,
    2 * ((2:ℝ) ^ ((605/1000 : ℝ)*n)) * hammingVolume n 5 * (n-1 : ℕ) <
      (Nat.choose (n-1) ((15*(n-1)-1)/100) : ℝ) ∧
    2 * ((2:ℝ) ^ ((7205/10000 : ℝ)*n)) * hammingVolume n 5 * (n-1 : ℕ) <
      (Nat.choose (n-1) ((20*(n-1)-1)/100) : ℝ) := by
  filter_upwards [
    absorb_layer_factors (605/1000) 606 (by norm_num),
    absorb_layer_factors (7205/10000) 721 (by norm_num),
    eventually_ge_atTop (1000000 : ℕ)] with n h₁ h₂ hn
  let t := (n-2)/140
  constructor
  · refine finish_layer (605/1000) 606 85 n t 21
      ((15*(n-1)-1)/100) h₁ ?_ ?_ ?_ ?_ (block_fifteen t)
    all_goals
      dsimp only [t]
      omega
  · refine finish_layer (7205/10000) 721 101 n t 28
      ((20*(n-1)-1)/100) h₂ ?_ ?_ ?_ ?_ (block_twenty t)
    all_goals
      dsimp only [t]
      omega

end NearCube
