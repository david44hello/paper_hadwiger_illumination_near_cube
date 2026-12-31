-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private lemma tilt_exp_quadratic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

private lemma tilt_log_bound :
    Real.log (4001 / 2000) < (1387 / 2000 : ℝ) := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4001 / 2000)).2
  have h := Real.sum_le_exp_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 1387 / 2000) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

private lemma tilt_exp_neg_bound :
    Real.exp (-(3 / 2)) < (9 / 40 : ℝ) := by
  rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 3 / 2) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

private lemma tilt_exp_small {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) :
    1 + 4001 / 1000 * u + Real.exp (-(3 * u)) ≤ 2 * Real.exp u := by
  have h₂ : u ^ 2 ≤ u / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hu' hu]
  have h₃ : u ^ 3 ≤ u / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ hu]
  have hbase : 0 ≤ 1 - 101 / 100 * u := by
    linarith only [hu']
  have hhalf : Real.exp (-(3 * u / 2)) ≤ 1 - 101 / 100 * u := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    calc
      1 ≤ (1 - 101 / 100 * u) *
          (1 + 3 * u / 2 + (3 * u / 2) ^ 2 / 2) := by
        linear_combination
          (7 / 640) * hu + (39 / 100) * h₂ + (909 / 800) * h₃
      _ ≤ (1 - 101 / 100 * u) * Real.exp (3 * u / 2) :=
        mul_le_mul_of_nonneg_left
          (tilt_exp_quadratic (by positivity : 0 ≤ 3 * u / 2)) hbase
  have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hhalf 2
  rw [sq, ← Real.exp_add,
    show -(3 * u / 2) + -(3 * u / 2) = -(3 * u) by ring] at hsq
  linear_combination
    2 * tilt_exp_quadratic hu + hsq +
      (201 / 10000) * h₂ + (179 / 20000) * hu

private lemma tilt_exp_large {u : ℝ} (hu : 1 / 2 ≤ u) :
    1 + 4001 / 1000 * u + Real.exp (-(3 * u)) ≤ 2 * Real.exp u := by
  have h₁ : Real.exp (-(3 * u)) ≤ Real.exp (-(3 / 2)) := by
    apply Real.exp_le_exp.mpr
    linarith only [hu]
  have ht := Real.add_one_le_exp (u - Real.log (4001 / 2000))
  rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 4001 / 2000)] at ht
  have ht' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 4001 / 2000)).mp ht
  linarith only [ht', h₁, tilt_exp_neg_bound, tilt_log_bound]

private lemma tilt_exp_uniform {u : ℝ} (hu : 0 ≤ u) :
    1 + 4001 / 1000 * u + Real.exp (-(3 * u)) ≤ 2 * Real.exp u := by
  rcases le_total u (1 / 2) with h | h
  · exact tilt_exp_small hu h
  · exact tilt_exp_large h

private lemma tilt_den_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < 2 - Real.exp (-t) := by
  have h : Real.exp (-t) ≤ Real.exp 0 := by
    apply Real.exp_le_exp.mpr
    linarith only [ht]
  rw [Real.exp_zero] at h
  linarith only [h]

private lemma tilt_pointwise_upper {t : ℝ} (ht : 0 < t) :
    Real.log ((1 + t) / (2 - Real.exp (-t))) / t ≤ 1000 / 4001 := by
  let u : ℝ := 1000 / 4001 * t
  have hu : 0 ≤ u := by
    unfold u
    positivity
  have htu : t = 4001 / 1000 * u := by
    unfold u
    ring
  have hshift : Real.exp (u + -t) ≤ Real.exp (-(3 * u)) := by
    apply Real.exp_le_exp.mpr
    linarith only [hu, htu]
  have h := tilt_exp_uniform hu
  have hd := tilt_den_pos ht.le
  apply (div_le_iff₀ ht).2
  change Real.log ((1 + t) / (2 - Real.exp (-t))) ≤ u
  apply (Real.log_le_iff_le_exp (div_pos (by linarith : 0 < 1 + t) hd)).2
  apply (div_le_iff₀ hd).2
  rw [mul_sub, ← Real.exp_add]
  linarith only [h, hshift, htu]

private lemma tilt_exp_two_fifths :
    Real.exp (2 / 5) < (3 / 2 : ℝ) := by
  have hbase : (39 : ℝ) / 40 ≤ Real.exp (-(1 / 40)) := by
    linarith only [Real.add_one_le_exp (-(1 / 40))]
  have hp := pow_le_pow_left₀
    (by norm_num : (0 : ℝ) ≤ 39 / 40) hbase 16
  rw [← Real.exp_nat_mul,
    show (↑(16 : ℕ) : ℝ) * -(1 / 40) = -(2 / 5) by norm_num] at hp
  have hneg : (2 : ℝ) / 3 < Real.exp (-(2 / 5)) :=
    lt_of_lt_of_le (by norm_num : (2 : ℝ) / 3 < (39 / 40 : ℝ) ^ 16) hp
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)] at hneg
  linarith only [hneg]

private lemma tilt_pointwise_lower :
    (0.20 : ℝ) < Real.log ((1 + (2 : ℝ)) / (2 - Real.exp (-2))) / 2 := by
  have hd := tilt_den_pos (by norm_num : (0 : ℝ) ≤ 2)
  have hrat : (3 : ℝ) / 2 < (1 + 2) / (2 - Real.exp (-2)) := by
    apply (lt_div_iff₀ hd).2
    linarith only [Real.exp_pos (-2)]
  have hlog : (2 : ℝ) / 5 < Real.log ((1 + 2) / (2 - Real.exp (-2))) := by
    apply (Real.lt_log_iff_exp_lt
      (lt_trans (by norm_num : (0 : ℝ) < 3 / 2) hrat)).2
    exact tilt_exp_two_fifths.trans hrat
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  exact lt_of_eq_of_lt (by norm_num : (0.20 : ℝ) * 2 = 2 / 5) hlog

theorem alpha_star_bounds : (0.20 : ℝ) < alphaStar ∧ alphaStar < (1/4 : ℝ) := by
  let f : Set.Ioi (0 : ℝ) → ℝ := fun t =>
    Real.log ((1 + t.val) / (2 - Real.exp (-t.val))) / t.val
  have hupper : ∀ t, f t ≤ 1000 / 4001 := by
    intro t
    exact tilt_pointwise_upper t.property
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨1000 / 4001, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hupper t
  let t₂ : Set.Ioi (0 : ℝ) := ⟨2, by norm_num⟩
  letI : Nonempty (Set.Ioi (0 : ℝ)) := ⟨t₂⟩
  change (0.20 : ℝ) < (⨆ t, f t) ∧ (⨆ t, f t) < 1 / 4
  constructor
  · exact lt_of_lt_of_le tilt_pointwise_lower (le_ciSup hbdd t₂)
  · exact lt_of_le_of_lt (ciSup_le hupper) (by norm_num)

end NearCube
