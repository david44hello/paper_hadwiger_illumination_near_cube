-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private lemma continuous_coord_zero :
    Continuous (fun x : Euc 1 => x 0) := by
  let p : Euc 1 →ₗ[ℝ] ℝ :=
    { toFun := fun x => x 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact p.continuous_of_finiteDimensional

private lemma coord_zero_ext {x y : Euc 1} (h : x 0 = y 0) : x = y := by
  ext i
  fin_cases i
  exact h

private lemma coord_zero_width_pos {K : Set (Euc 1)} (h : IsConvexBody K)
    {a b : Euc 1} (hmin : ∀ x ∈ K, a 0 ≤ x 0)
    (hmax : ∀ x ∈ K, x 0 ≤ b 0) : 0 < b 0 - a 0 := by
  obtain ⟨x, hx⟩ := h.interior_nonempty
  let v : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  have hv : v ≠ 0 := by
    intro heq
    have hc := congrArg (fun z : Euc 1 => z 0) heq
    change (1 : ℝ) = 0 at hc
    exact one_ne_zero hc
  obtain ⟨_, t, ht, hxt⟩ := illuminates_of_mem_interior hv hx
  have h₁ := hmin x (interior_subset hx)
  have h₂ := hmax (x + t • v) (interior_subset hxt)
  change x 0 + t * 1 ≤ b 0 at h₂
  linarith

theorem one_dim_parallelotope {K : Set (Euc 1)} (h : IsConvexBody K) :
    IsParallelotope K := by
  obtain ⟨a, ha, hmin⟩ :=
    h.isCompact.exists_isMinOn h.nonempty continuous_coord_zero.continuousOn
  obtain ⟨b, hb, hmax⟩ :=
    h.isCompact.exists_isMaxOn h.nonempty continuous_coord_zero.continuousOn
  let d : ℝ := b 0 - a 0
  have hd : 0 < d :=
    coord_zero_width_pos h (a := a) (b := b)
      (fun _ hx => hmin hx) (fun _ hx => hmax hx)
  let L : Euc 1 ≃ₗ[ℝ] Euc 1 :=
    { toFun := fun x => d • x
      invFun := fun x => d⁻¹ • x
      left_inv := by
        intro x
        simp only [smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
      right_inv := by
        intro x
        simp only [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
      map_add' := fun x y => smul_add d x y
      map_smul' := fun c x => smul_comm d c x }
  let e : Euc 1 ≃ᵃ[ℝ] Euc 1 :=
    L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ a)
  have he (x : Euc 1) : (e x) 0 = d * x 0 + a 0 := by
    rfl
  refine ⟨e, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx₀ : 0 ≤ x 0 := (hx 0).1
    have hx₁ : x 0 ≤ 1 := (hx 0).2
    have heq : e x = (1 - x 0) • a + x 0 • b := by
      apply coord_zero_ext
      rw [he]
      change d * x 0 + a 0 = (1 - x 0) * a 0 + x 0 * b 0
      dsimp [d]
      ring
    rw [heq]
    exact h.convex ha hb (sub_nonneg.mpr hx₁) hx₀ (sub_add_cancel 1 (x 0))
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have hy₁ : a 0 ≤ y 0 := hmin hy
    have hy₂ : y 0 ≤ b 0 := hmax hy
    have hval := he (e.symm y)
    rw [e.apply_symm_apply] at hval
    have hdval : d + a 0 = b 0 := sub_add_cancel _ _
    intro i
    fin_cases i
    change 0 ≤ (e.symm y) 0 ∧ (e.symm y) 0 ≤ 1
    constructor
    · apply le_of_not_gt
      intro hneg
      have hm := mul_neg_of_pos_of_neg hd hneg
      linarith only [hm, hval, hy₁]
    · apply le_of_not_gt
      intro hgt
      have hm := mul_lt_mul_of_pos_left hgt hd
      linarith only [hm, hval, hy₂, hdval]

end NearCube
