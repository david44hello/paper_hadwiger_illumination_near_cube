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

theorem equal_rescale (hk : 1 ≤ k) (hpos : 0 < loss u y)
    (hform : form u (diagonal v) = 0)
    (ho : ∀ i ∉ H, (k:ℝ) * |u i| = loss u y)
    (hi : ∀ i ∈ H, loss u y ≤ (k:ℝ) * |u i|)
    (hy : ∀ i ∈ H, u i ≠ 0 → y i = 1/2 ∧ u i * diagonal v i = |u i|) :
    (∀ i ∈ H, y i = 1/2) ∧ shape H v (scaleForm k y u) ∧
    loss (scaleForm k y u) y = k := by
  let c : ℝ := (k : ℝ) / loss u y
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc : 0 ≤ c := div_nonneg (zero_le_one.trans hk') hpos.le
  have hscale (i : Fin m) : scaleForm k y u i = c * u i := by
    rfl
  have hin (i : Fin m) (hiH : i ∈ H) :
      y i = 1/2 ∧ u i * diagonal v i = |u i| := by
    apply hy i hiH
    intro hz
    have h := hi i hiH
    rw [hz, abs_zero, mul_zero] at h
    exact (not_le_of_gt hpos) h
  have hlin (x : Euc m) :
      form (scaleForm k y u) x = c * form u x := by
    rw [form_apply, form_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hscale, mul_assoc]
  have hweight (i : Fin m) :
      c * |u i| = (k : ℝ) * |u i| / loss u y := by
    unfold c
    rw [div_mul_eq_mul_div]
  refine ⟨fun i hiH => (hin i hiH).1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hiH
    rw [hscale, mul_assoc, (hin i hiH).2, hweight, le_div_iff₀ hpos, one_mul]
    exact hi i hiH
  · intro i hiH
    rw [hscale, abs_mul, abs_of_nonneg hc, hweight, ho i hiH, div_self hpos.ne']
  · rw [hlin, hform, mul_zero]
  · have hsum :
        (∑ i, max (scaleForm k y u i) 0) = c * ∑ i, max (u i) 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hscale]
      rcases le_total 0 (u i) with h | h
      · rw [max_eq_left (mul_nonneg hc h), max_eq_left h]
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc h),
          max_eq_right h, mul_zero]
    rw [loss_eq, hsum, hlin, ← mul_sub, ← loss_eq u y]
    exact div_mul_cancel₀ (k : ℝ) hpos.ne'

end NearCube
