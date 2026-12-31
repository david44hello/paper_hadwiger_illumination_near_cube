-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EqualData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {H : Finset (Fin m)} {y : Euc m} {b v : Word m}
  {u : Coords m} {a : Word m → Coords m}

private lemma paritySign_abs_one (w : Word m) : |paritySign w| = 1 := by
  have h : ∀ S : Finset (Fin m), |∏ i ∈ S, diagonal w i| = 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, abs_mul, ih, mul_one]
      rcases diagonal_entry w i with hd | hd <;> simp [hd]
  exact h Finset.univ

private lemma bias_coordinate_lower {x c d : ℝ}
    (hd : d = 1 ∨ d = -1) (hc : |c * d - 2| < 1/10) :
    2 * (d * x) - 1/10 * |x| ≤ x * c := by
  have hd' : |d| = 1 := by
    rcases hd with rfl | rfl <;> norm_num
  have herr : |(c * d - 2) * (d * x)| ≤ 1/10 * |x| := by
    rw [abs_mul, abs_mul, hd', one_mul]
    exact mul_le_mul_of_nonneg_right hc.le (abs_nonneg x)
  have hid : (c * d - 2) * (d * x) = x * c - 2 * (d * x) := by
    rcases hd with rfl | rfl <;> ring
  rw [hid] at herr
  linarith only [(abs_le.mp herr).1]

private lemma bias_aligned_word (H : Finset (Fin m)) (b : Word m)
    (e : Coords m) :
    ∃ w, outerMatch H b w ∧
      (∑ i ∈ H, diagonal w i * e i) = ∑ i ∈ H, |e i| := by
  let w : Word m := fun i => if i ∈ H then decide (e i < 0) else b i
  refine ⟨w, ?_, ?_⟩
  · intro i hi
    simp [w, hi]
  · apply Finset.sum_congr rfl
    intro i hi
    change (-(if w i then (1 : ℝ) else -1)) * e i = |e i|
    by_cases h : e i < 0
    · simp [w, hi, h, abs_of_neg h]
    · simp [w, hi, h, abs_of_nonneg (le_of_not_gt h)]

theorem bias_clash (hH : 2 ≤ H.card) (p : Fin m) {ε : ℝ} (hε : 0 < ε)
    (b : Word m) (e : Coords m)
    (hchoose : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∃ v, outerMatch H b v ∧ paritySign v = s ∧ 0 ≤ ∑ i ∈ H, diagonal v i * e i)
    (hclose : ∀ v, outerMatch H b v → ∀ i,
      |a v i * diagonal v i - (if i ∈ H then 2 else -1)| < 1/10)
    (hineq : ∀ v, outerMatch H b v →
      2 * (∑ i ∈ H, e i * a v i) ≤ ε * paritySign v * (a v p * diagonal v p)) :
    False := by
  have hbound (w : Word m) (hw : outerMatch H b w) :
      2 * (∑ i ∈ H, diagonal w i * e i) - 1/10 * (∑ i ∈ H, |e i|) ≤
        ∑ i ∈ H, e i * a w i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hc := hclose w hw i
    rw [if_pos hi] at hc
    exact bias_coordinate_lower (diagonal_entry w i) hc
  obtain ⟨w, hw, halign⟩ := bias_aligned_word H b e
  have hwp : |a w p * diagonal w p| ≤ 21/10 := by
    have hp := hclose w hw p
    split_ifs at hp <;>
      rcases abs_lt.mp hp with ⟨hl, hu⟩ <;>
      apply abs_le.mpr <;> constructor <;> linarith only [hl, hu]
  have hr : ε * paritySign w * (a w p * diagonal w p) ≤ ε * (21/10) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hε.le
    refine (le_abs_self _).trans ?_
    rw [abs_mul, paritySign_abs_one, one_mul]
    exact hwp
  have hmass : (∑ i ∈ H, |e i|) ≤ ε := by
    have hlower := hbound w hw
    rw [halign] at hlower
    have hupper := (hineq w hw).trans hr
    linarith only [hlower, hupper, hε]
  let s : ℝ := if p ∈ H then -1 else 1
  have hs : s = 1 ∨ s = -1 := by
    by_cases hp : p ∈ H <;> simp [s, hp]
  obtain ⟨v, hv, hpar, hsum⟩ := hchoose s hs
  have hadv : paritySign v * (a v p * diagonal v p) ≤ -(9/10) := by
    have hc := hclose v hv p
    rw [hpar]
    by_cases hp : p ∈ H
    · rw [if_pos hp] at hc
      simp only [s, if_pos hp, neg_one_mul]
      linarith only [(abs_lt.mp hc).1]
    · rw [if_neg hp] at hc
      simp only [s, if_neg hp, one_mul]
      linarith only [(abs_lt.mp hc).2]
  have hupper := hineq v hv
  rw [mul_assoc ε] at hupper
  have hfinal := hupper.trans (mul_le_mul_of_nonneg_left hadv hε.le)
  have hlower := hbound v hv
  linarith only [hε, hmass, hsum, hlower, hfinal]

end NearCube
