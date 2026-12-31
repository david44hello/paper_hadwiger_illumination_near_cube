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

private lemma form_bias_eq (u : Coords m) (v : Word m) (p : Fin m) (ε : ℝ) :
    form u (bias p ε v) =
      form u (diagonal v) + ε * paritySign v * (u p * diagonal v p) := by
  rw [form_apply, form_apply]
  calc
    _ = ∑ i : Fin m, (u i * diagonal v i +
          if i = p then ε * paritySign v * (u p * diagonal v p) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      change u i * ((1 + if i = p then ε * paritySign v else 0) *
        diagonal v i) = _
      by_cases h : i = p <;> simp [h] <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp

private lemma twice_max_sub_eq_abs (t : ℝ) :
    2 * max t 0 - t = |t| := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, abs_of_nonneg h]
    ring
  · rw [max_eq_right h, abs_of_nonpos h]
    ring

private lemma outer_coordinate_eq (he : atEnds H b y) (hv : outerMatch H b v)
    (i : Fin m) (hi : i ∉ H) :
    2 * y i + diagonal v i = 1 := by
  rw [he i hi]
  change 2 * (if b i then (1 : ℝ) else 0) +
    (-(if v i then (1 : ℝ) else -1)) = 1
  rw [hv i hi]
  cases b i <;> norm_num

theorem bias_bound (he : atEnds H b y) (hv : outerMatch H b v) (p : Fin m) (ε : ℝ)
    (ho : 2 * loss u y ≤ ∑ i ∈ Hᶜ, |u i|)
    (hf : 0 ≤ form u (bias p ε v)) :
    2 * (∑ i ∈ H, (1/2-y i)*u i) ≤ ε * paritySign v * (u p * diagonal v p) := by
  let f : Fin m → ℝ := fun i =>
    2 * (max (u i) 0 - u i * y i) - u i * diagonal v i
  have hsum : (∑ i, f i) = 2 * loss u y - form u (diagonal v) := by
    dsimp only [f, loss]
    rw [form_apply, Finset.mul_sum, Finset.sum_sub_distrib]
  have hH : 2 * (∑ i ∈ H, (1/2-y i)*u i) ≤ ∑ i ∈ H, f i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    dsimp only [f]
    rcases diagonal_entry v i with hd | hd
    · rw [hd]
      nlinarith only [le_max_left (u i) (0 : ℝ)]
    · rw [hd]
      nlinarith only [le_max_right (u i) (0 : ℝ)]
  have hO : (∑ i ∈ Hᶜ, f i) = ∑ i ∈ Hᶜ, |u i| := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : i ∉ H := Finset.mem_compl.mp hi
    calc
      f i = 2 * max (u i) 0 - u i * (2 * y i + diagonal v i) := by
        dsimp only [f]
        ring
      _ = |u i| := by
        rw [outer_coordinate_eq he hv i hi', mul_one, twice_max_sub_eq_abs]
  rw [← Finset.sum_add_sum_compl H f, hO] at hsum
  rw [form_bias_eq] at hf
  linarith only [hH, hsum, ho, hf]

end NearCube
