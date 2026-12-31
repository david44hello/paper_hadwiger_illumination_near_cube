-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

theorem supported_box (hin : box (0:Euc n) r ⊆ K) (hr : 0 ≤ r) :
    supportedCore K r 0 := by
  intro w x u hu j
  have hzero (l : Fin n) : depth w (0 : Euc n) l = 1 := by
    change 1 - signedVertex w l * (0 : ℝ) = 1
    rw [mul_zero, sub_zero]
  simpa only [hzero, zero_mul, add_zero] using support_box hin hr hu

theorem supported_cross (hin : thickHalf n 0.316 ⊆ K) :
    supportedCore K (1/2) 0.316 := by
  intro w x u hu j
  obtain ⟨s, hs, hsu⟩ :
      ∃ s : ℝ, |s| = 0.316 ∧ s * u j = 0.316 * |u j| := by
    rcases le_total 0 (u j) with hj | hj
    · refine ⟨0.316, by norm_num, ?_⟩
      rw [abs_of_nonneg hj]
    · refine ⟨-0.316, by norm_num, ?_⟩
      rw [abs_of_nonpos hj, neg_mul, mul_neg]
  let z : Euc n :=
    WithLp.toLp 2 (fun l : Fin n => if l = j then signedVertex w j * s else 0)
  have hz (l : Fin n) :
      reflectAt w z l = if l = j then s else 0 := by
    change signedVertex w l * (if l = j then signedVertex w j * s else 0) =
      if l = j then s else 0
    by_cases hlj : l = j
    · subst l
      simp only [if_pos rfl]
      change (if w j then (1 : ℝ) else -1) *
        ((if w j then (1 : ℝ) else -1) * s) = s
      cases w j <;> simp
    · simp only [if_neg hlj, mul_zero]
  have hzsum : (∑ l, |z l|) = 0.316 := by
    rw [Finset.sum_eq_single j]
    · rw [← reflected_abs w z j, hz, if_pos rfl, hs]
    · intro l _ hlj
      rw [← reflected_abs w z l, hz, if_neg hlj, abs_zero]
    · simp
  have hbox : box z (1/2) ⊆ K := by
    intro y hy
    apply hin
    refine ⟨y - z, ?_, ?_⟩
    · intro l
      change |(y l - z l) - (0 : ℝ)| ≤ 1/2
      rw [sub_zero]
      exact hy l
    · have hsub (l : Fin n) : y l - (y - z) l = z l := by
        change y l - (y l - z l) = z l
        ring
      simp only [hsub]
      exact hzsum.le
  have hdot : (∑ l, reflectAt w z l * u l) = 0.316 * |u j| := by
    rw [Finset.sum_eq_single j]
    · rw [hz, if_pos rfl, hsu]
    · intro l _ hlj
      rw [hz, if_neg hlj, zero_mul]
    · simp
  have hsup := support_box hbox (by norm_num) hu
  have heq : (∑ l, (depth w z l - depth w x l) * u l) =
      (∑ l, (1 - depth w x l) * u l) - ∑ l, reflectAt w z l * u l := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro l _
    unfold depth
    ring
  rw [heq, hdot] at hsup
  exact le_sub_iff_add_le.mp hsup

end NearCube
