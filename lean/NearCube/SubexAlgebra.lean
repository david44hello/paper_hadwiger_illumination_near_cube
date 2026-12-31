-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FrameData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

private lemma subexp_dyadic {m N : ℕ} (hm : 0 < m) (h : m ≤ N) :
    ∃ t : ℕ, 2^t * m ≤ N ∧ N < 2 * (2^t * m) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hprev : m ≤ N
    · obtain ⟨t, hlo, hhi⟩ := ih hprev
      by_cases hlt : N + 1 < 2 * (2^t * m)
      · exact ⟨t, by omega, hlt⟩
      · have he : (2 : ℕ)^(t+1) * m = 2 * (2^t * m) := by
          rw [pow_succ]
          ring
        refine ⟨t+1, ?_⟩
        rw [he]
        constructor <;> omega
    · refine ⟨0, ?_⟩
      rw [pow_zero, one_mul]
      constructor <;> omega

private lemma subexp_log_two : (7 : ℝ) / 12 ≤ Real.log 2 := by
  have h₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3/4 by norm_num)
  have h₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2/3 by norm_num)
  have he : Real.log ((3 : ℝ)/4) + Real.log ((2 : ℝ)/3) =
      -Real.log 2 := by
    rw [← Real.log_mul (show (3 : ℝ)/4 ≠ 0 by norm_num)
      (show (2 : ℝ)/3 ≠ 0 by norm_num),
      show (3 : ℝ)/4 * (2/3) = (2 : ℝ)⁻¹ by norm_num,
      Real.log_inv]
  linarith only [h₁, h₂, he]

private lemma subexp_frame_bound {s k : ℕ} (hk : 0 < k) (hs : 2^s ≤ k) :
    ((4*(s+4)+1 : ℕ) : ℝ) ≤ 40 * Real.log ((k : ℝ)+1) := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show 1 ≤ k by omega)
  have hs' : (2 : ℝ)^s ≤ (k : ℝ) := by
    exact_mod_cast hs
  have hbase := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) ≤ (k : ℝ)+1 by linarith)
  have hpow := Real.log_le_log (show (0 : ℝ) < 2^s by positivity)
    (show (2 : ℝ)^s ≤ (k : ℝ)+1 by linarith)
  rw [Real.log_pow] at hpow
  have hmul := mul_le_mul_of_nonneg_left subexp_log_two
    (show (0 : ℝ) ≤ (s : ℝ) by positivity)
  push_cast
  nlinarith only [subexp_log_two, hbase, hpow, hmul]

private lemma subexp_count_bound {m a k : ℕ} (hm : 0 < m)
    (hb : 2*a ≤ 8*k)
    (hc : ∀ t : ℕ, 2^t * m ≤ n → (2^t-1)*a ≤ 2^t*k) :
    n*a ≤ n*k + 6*m*k := by
  have hgap : n * (a-k) ≤ 6*m*k := by
    by_cases hsmall : n < 2*m
    · calc
        n * (a-k) ≤ 2*m * (3*k) := Nat.mul_le_mul (by omega) (by omega)
        _ = 6*m*k := by ring
    · obtain ⟨t, hfit, hnext⟩ :=
        subexp_dyadic hm (show m ≤ n by omega)
      let d : ℕ := 2^t
      have hcol : (d-1)*a ≤ d*k := hc t hfit
      change n < 2 * (d*m) at hnext
      have hd : 2 ≤ d := by
        by_contra h
        have hle := Nat.mul_le_mul_right m (show d ≤ 1 by omega)
        rw [one_mul] at hle
        omega
      have hdk : d*k = (d-1)*k + k := by
        calc
          d*k = (d-1+1)*k := by
            rw [Nat.sub_add_cancel (show 1 ≤ d by omega)]
          _ = (d-1)*k + k := by rw [add_mul, one_mul]
      rw [hdk] at hcol
      have hdiff : (d-1)*(a-k) ≤ k := by
        rw [Nat.mul_sub]
        omega
      have hsize : n ≤ 6*m*(d-1) := by
        calc
          n ≤ 2 * (d*m) := hnext.le
          _ = 2*d*m := by ring
          _ ≤ 6*(d-1)*m := Nat.mul_le_mul_right m (by omega)
          _ = 6*m*(d-1) := by ring
      calc
        n * (a-k) ≤ 6*m*(d-1)*(a-k) :=
          Nat.mul_le_mul_right (a-k) hsize
        _ = 6*m*((d-1)*(a-k)) := by rw [mul_assoc (6*m)]
        _ ≤ 6*m*k := Nat.mul_le_mul_left (6*m) hdiff
  rw [Nat.mul_sub] at hgap
  omega

theorem subexp_algebra {k h a : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ha : h ≤ 2*a) (hb : 2*a ≤ 8*k)
    (hcolor : ∀ r t : ℕ, h < 2^r → 2^t * (4*r+1) ≤ n →
      (2^t-1)*a ≤ 2^t*k) :
    (2:ℝ)*a ≤ (2 + 500 * Real.log ((k:ℝ)+1) / n) * k := by
  obtain ⟨s, hsk, hks⟩ :=
    subexp_dyadic (m := 1) (N := k) (by decide) (by omega)
  rw [mul_one] at hsk hks
  let r : ℕ := s+4
  let m : ℕ := 4*r+1
  have hm : 0 < m := by
    dsimp [m]
    omega
  have hr : h < 2^r := by
    calc
      h ≤ 8*k := ha.trans hb
      _ < 8 * (2 * 2^s) := Nat.mul_lt_mul_of_pos_left hks (by decide)
      _ = 2^r := by
        change 8 * (2 * 2^s) = 2^(s+4)
        rw [pow_add]
        ring
  have hmLog : (m : ℝ) ≤ 40 * Real.log ((k : ℝ)+1) :=
    subexp_frame_bound hk hsk
  have hnat : n*a ≤ n*k + 6*m*k :=
    subexp_count_bound hm hb (fun t ht => hcolor r t hr ht)
  have hreal : (n : ℝ)*a ≤ (n : ℝ)*k + 6*(m : ℝ)*k := by
    exact_mod_cast hnat
  have hcoef : 12*(m : ℝ) ≤ 500 * Real.log ((k : ℝ)+1) := by
    linarith only [hmLog, show (0 : ℝ) ≤ (m : ℝ) by positivity]
  have hscaled := mul_le_mul_of_nonneg_right hcoef
    (show (0 : ℝ) ≤ (k : ℝ) by positivity)
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv : 2*(a : ℝ) - 2*k ≤
      500 * Real.log ((k : ℝ)+1) / n * k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn']
    nlinarith only [hreal, hscaled]
  rw [add_mul]
  linarith only [hdiv]

end NearCube
