-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private theorem box_parallelotope {n : ℕ} {r : ℝ} (hr : 0 < r) (z : Euc n) :
    IsParallelotope (box z r) := by
  have h : 2 * r ≠ 0 := by positivity
  let L : Euc n ≃ₗ[ℝ] Euc n :=
    { toFun := fun x => (2 * r) • x
      invFun := fun x => (2 * r)⁻¹ • x
      left_inv := by
        intro x
        change (2 * r)⁻¹ • ((2 * r) • x) = x
        rw [smul_smul, inv_mul_cancel₀ h, one_smul]
      right_inv := by
        intro x
        change (2 * r) • ((2 * r)⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ h, one_smul]
      map_add' := fun x y => smul_add (2 * r) x y
      map_smul' := fun a x => smul_comm (2 * r) a x }
  let b : Euc n := WithLp.toLp 2 (fun i => z i - r)
  have hadd (v p : Euc n) : L (v + p) + b = L v + (L p + b) := by
    rw [map_add, add_assoc]
  let e : Euc n ≃ᵃ[ℝ] Euc n :=
    { toEquiv :=
        { toFun := fun x => L x + b
          invFun := fun y => L.symm (y - b)
          left_inv := by
            intro x
            change L.symm (L x + b - b) = x
            rw [add_sub_cancel_right, L.symm_apply_apply]
          right_inv := by
            intro y
            change L (L.symm (y - b)) + b = y
            rw [L.apply_symm_apply, sub_add_cancel] }
      linear := L
      map_vadd' := by
        intros
        exact hadd _ _ }
  have he (x : Euc n) (i : Fin n) :
      e x i = (2 * r) * x i + (z i - r) := by
    rfl
  have hmem (x : Euc n) : e x ∈ box z r ↔ x ∈ unitCube n := by
    change (∀ i, |e x i - z i| ≤ r) ↔
      ∀ i, x i ∈ Set.Icc (0 : ℝ) 1
    refine forall_congr' fun i => ?_
    rw [he, abs_le, Set.mem_Icc]
    constructor
    · rintro ⟨hl, hu⟩
      constructor
      · apply (mul_le_mul_iff_right₀ hr).mp
        linarith
      · apply (mul_le_mul_iff_right₀ hr).mp
        linarith
    · rintro ⟨hl, hu⟩
      have hl' := mul_le_mul_of_nonneg_left hl hr.le
      have hu' := mul_le_mul_of_nonneg_left hu hr.le
      constructor <;> linarith
  refine ⟨e, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hmem x).mpr hx
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, (hmem x).mp hy, rfl⟩

theorem box_body {n : ℕ} {r : ℝ} (hr : 0 < r) (z : Euc n) :
    IsConvexBody (box z r) := by
  exact (box_parallelotope hr z).isConvexBody

theorem outer_parallelotope (n : ℕ) : IsParallelotope (Q n) := by
  exact box_parallelotope zero_lt_one (0 : Euc n)

end NearCube
