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

theorem factor_bound (hK : IsConvexBody K) :
    ∃ M : ℝ, ∀ (G : Euc n ≃ᵃ[ℝ] Euc n) (c : Euc n),
      c ∈ G '' K → G '' K ⊆ Q n →
      ‖(G.linear.toLinearMap.toContinuousLinearMap : Euc n →L[ℝ] Euc n)‖ ≤ M ∧
      ‖G 0‖ ≤ M ∧ ‖c‖ ≤ M := by
  obtain ⟨p, hp⟩ := hK.interior_nonempty
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨q, _, hmax⟩ := (outer_body n).isCompact.exists_isMaxOn
    (outer_body n).nonempty continuous_norm.continuousOn
  have hQ (u : Euc n) (hu : u ∈ Q n) : ‖u‖ ≤ ‖q‖ := hmax hu
  let B : ℝ := 2 * ‖q‖ / ρ
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  refine ⟨max B (‖q‖ + B * ‖p‖), ?_⟩
  intro G c hc hout
  let L : Euc n →L[ℝ] Euc n := G.linear.toLinearMap.toContinuousLinearMap
  have hadd (u v : Euc n) : G (u + v) = L u + G v := by
    exact G.toAffineMap.map_vadd v u
  have hG (u : Euc n) (hu : u ∈ K) : ‖G u‖ ≤ ‖q‖ :=
    hQ (G u) (hout ⟨u, hu, rfl⟩)
  have hGp : ‖G p‖ ≤ ‖q‖ := hG p (interior_subset hp)
  have hL : ‖L‖ ≤ B := by
    refine L.opNorm_le_bound hB ?_
    intro u
    by_cases hu : u = 0
    · simp [hu]
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have ht : 0 < ρ / ‖u‖ := div_pos hρ hn
    have hmem : (ρ / ‖u‖) • u + p ∈ K := by
      apply hball
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      apply le_of_eq
      rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hn.ne']
    have hdiff : L ((ρ / ‖u‖) • u) = G ((ρ / ‖u‖) • u + p) - G p := by
      exact eq_sub_of_add_eq (hadd _ p).symm
    have hle : ‖L ((ρ / ‖u‖) • u)‖ ≤ 2 * ‖q‖ := by
      rw [hdiff, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hG _ hmem) hGp)
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le] at hle
    calc
      ‖L u‖ ≤ 2 * ‖q‖ / (ρ / ‖u‖) := by
        apply (le_div_iff₀ ht).mpr
        rw [mul_comm]
        exact hle
      _ = B * ‖u‖ := by
        dsimp [B]
        field_simp <;> ring
  have hzero : G 0 = G p - L p := by
    apply eq_sub_of_add_eq
    rw [add_comm, ← hadd p 0, add_zero]
  refine ⟨hL.trans (le_max_left _ _), ?_, ?_⟩
  · calc
      ‖G 0‖ = ‖G p - L p‖ := by rw [hzero]
      _ ≤ ‖G p‖ + ‖L p‖ := norm_sub_le _ _
      _ ≤ ‖q‖ + B * ‖p‖ :=
        add_le_add hGp ((L.le_opNorm p).trans
          (mul_le_mul_of_nonneg_right hL (norm_nonneg p)))
      _ ≤ max B (‖q‖ + B * ‖p‖) := le_max_right _ _
  · calc
      ‖c‖ ≤ ‖q‖ := hQ c (hout hc)
      _ ≤ ‖q‖ + B * ‖p‖ :=
        le_add_of_nonneg_right (mul_nonneg hB (norm_nonneg p))
      _ ≤ max B (‖q‖ + B * ‖p‖) := le_max_right _ _

end NearCube
