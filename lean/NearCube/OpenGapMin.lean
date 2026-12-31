-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {a b : Coords m} {v w : Word m}
  {i : Fin m} {A : Finset (Word m)}

private lemma cubeCorner_eq_zero_or_one (v : Word m) (j : Fin m) :
    cubeCorner v j = 0 ∨ cubeCorner v j = 1 := by
  change (if v j then (1 : ℝ) else 0) = 0 ∨ (if v j then (1 : ℝ) else 0) = 1
  cases v j <;> simp

private lemma continuous_coord (j : Fin m) :
    Continuous (fun y : Euc m => y j) := by
  let f : Euc m →ₗ[ℝ] ℝ := form (fun l => if l = j then (1 : ℝ) else 0)
  have h : (fun y : Euc m => y j) = f := by
    funext y
    dsimp only [f]
    rw [form_apply, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [hlj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [h]
  exact f.continuous_of_finiteDimensional

theorem edge_nearest (hc : IsCompact F) (he : meetsOpenEdges F)
    (ho : F ⊆ unitCube m) (hv : cubeCorner v ∉ F) (i : Fin m) :
    ∃ z ∈ F, edgePoint v i z ∧ 0 < edgeGap v z i ∧ edgeGap v z i < 1 ∧
      ∀ y ∈ F, edgePoint v i y → edgeGap v z i ≤ edgeGap v y i := by
  let S : Set (Euc m) := F ∩ {y : Euc m | ∀ j, j ≠ i → y j = cubeCorner v j}
  have hS_closed_eq : IsClosed {y : Euc m | ∀ j, j ≠ i → y j = cubeCorner v j} := by
    have hEq : {y : Euc m | ∀ j, j ≠ i → y j = cubeCorner v j} =
        ⋂ (j : Fin m), ⋂ (_ : j ≠ i), {y : Euc m | y j = cubeCorner v j} := by
      ext y
      simp
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_coord j) continuous_const
  have hS_compact : IsCompact S :=
    hc.of_isClosed_subset (hc.isClosed.inter hS_closed_eq) Set.inter_subset_left
  obtain ⟨x₀, hx₀F, hx₀_oo, hx₀_eq⟩ := he v i
  have hx₀S : x₀ ∈ S := ⟨hx₀F, hx₀_eq⟩
  have hx₀_gap_lt : edgeGap v x₀ i < 1 := by
    change |x₀ i - cubeCorner v i| < 1
    rw [abs_lt]
    rcases cubeCorner_eq_zero_or_one v i with hci | hci
    · rw [hci]
      exact ⟨by linarith [hx₀_oo.1], by linarith [hx₀_oo.2]⟩
    · rw [hci]
      exact ⟨by linarith [hx₀_oo.1], by linarith [hx₀_oo.2]⟩
  have hcont : Continuous (fun y : Euc m => edgeGap v y i) := by
    change Continuous (fun y : Euc m => |y i - cubeCorner v i|)
    exact continuous_abs.comp ((continuous_coord i).sub continuous_const)
  obtain ⟨z, hzS, hz_min⟩ := hS_compact.exists_isMinOn ⟨x₀, hx₀S⟩ hcont.continuousOn
  have hzF : z ∈ F := hzS.1
  have hz_eq : ∀ j, j ≠ i → z j = cubeCorner v j := hzS.2
  have hgap_lt : edgeGap v z i < 1 := lt_of_le_of_lt (hz_min hx₀S) hx₀_gap_lt
  have hgap_pos : 0 < edgeGap v z i := by
    change 0 < |z i - cubeCorner v i|
    rw [abs_pos, sub_ne_zero]
    intro hzi
    apply hv
    have hzeq : z = cubeCorner v := by
      ext j
      by_cases hj : j = i
      · subst hj
        exact hzi
      · exact hz_eq j hj
    rw [← hzeq]
    exact hzF
  have hz_icc : z i ∈ Set.Icc (0 : ℝ) 1 := (ho hzF) i
  have hz_oo : z i ∈ Set.Ioo (0 : ℝ) 1 := by
    have hpos : 0 < |z i - cubeCorner v i| := hgap_pos
    have hlt : |z i - cubeCorner v i| < 1 := hgap_lt
    rcases cubeCorner_eq_zero_or_one v i with hci | hci
    · rw [hci] at hpos hlt
      rw [abs_of_nonneg (by linarith [hz_icc.1])] at hpos hlt
      exact ⟨by linarith, by linarith⟩
    · rw [hci] at hpos hlt
      rw [abs_of_nonpos (by linarith [hz_icc.2])] at hpos hlt
      exact ⟨by linarith, by linarith⟩
  exact ⟨z, hzF, ⟨hz_oo, hz_eq⟩, hgap_pos, hgap_lt, fun y hyF hyep => hz_min ⟨hyF, hyep.2⟩⟩

end NearCube
