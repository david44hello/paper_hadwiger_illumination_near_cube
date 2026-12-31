-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.Examples

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma compact_shrink_add {S T : Set (Euc n)} (hS : IsCompact S)
    {p : Euc n} (hp : p ∈ interior T) :
    ∃ t : ℝ, 1 ≤ t ∧ ∀ x ∈ S, t⁻¹ • x + p ∈ T := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨M, hM⟩ := (hS.image continuous_norm).bddAbove
  obtain ⟨t, ht⟩ := exists_gt (max 1 (M / δ))
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht.le
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hMt : M < t * δ :=
    (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt ht)
  refine ⟨t, ht1, ?_⟩
  intro x hx
  have hxM : ‖x‖ ≤ M := hM (Set.mem_image_of_mem _ hx)
  apply hball
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0), mul_comm, ← div_eq_mul_inv]
  apply (div_lt_iff₀ ht0).mpr
  rw [mul_comm δ t]
  exact hxM.trans_lt hMt

private lemma small_box_subset {T : Set (Euc n)} {z : Euc n} {t : ℝ}
    (ht : 0 < t) (h : ∀ q ∈ Q n, t⁻¹ • q + z ∈ T) :
    box z t⁻¹ ⊆ T := by
  intro y hy
  have hq : t • (y - z) ∈ Q n := by
    intro i
    change |t * (y i - z i) - (0 : ℝ)| ≤ 1
    rw [sub_zero, abs_mul, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (hy i) ht.le).trans
      (mul_inv_cancel₀ ht.ne').le
  have hmem := h _ hq
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, sub_add_cancel] at hmem
  exact hmem

theorem factor_nonempty (hK : IsConvexBody K) : (distanceFactors K).Nonempty := by
  have hzero : (0 : Euc n) ∈ interior (Q n) := by
    change (0 : Euc n) ∈ interior (box (0 : Euc n) 1)
    apply strict_box_mem_interior
    intro i
    simp
  obtain ⟨R, hR, hout⟩ := compact_shrink_add hK.isCompact hzero
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let L : Euc n ≃ₗ[ℝ] Euc n :=
    { toFun := fun v => R⁻¹ • v
      invFun := fun v => R • v
      left_inv := fun v => by simp [smul_smul, hR0.ne']
      right_inv := fun v => by simp [smul_smul, hR0.ne']
      map_add' := fun v w => smul_add R⁻¹ v w
      map_smul' := fun a v => smul_comm R⁻¹ a v }
  let G : Euc n ≃ᵃ[ℝ] Euc n := L.toAffineEquiv
  obtain ⟨z, hz⟩ := (hK.affine_image G).interior_nonempty
  obtain ⟨t, ht, hin⟩ := compact_shrink_add (outer_body n).isCompact hz
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  refine ⟨t, ht, G, z, small_box_subset ht0 hin, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change R⁻¹ • x ∈ Q n
  simpa only [add_zero] using hout x hx

end NearCube
