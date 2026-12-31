-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Reduction
public import NearCube.CompactFrame
public import NearCube.Half
public import NearCube.Windows
public import NearCube.Cross
public import NearCube.TrueRow
public import NearCube.TrialSelection
public import NearCube.GainAssembly

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

theorem improve_rows (hn : 2 ≤ n) : rowImprovement n := by
  intro F z r hr hr' pl heq
  obtain ⟨P⟩ := representatives_exist hn pl hr hr' heq
  refine ⟨P.pts,fun w => (P.fixed w).1,?_⟩
  intro i
  by_cases good : ∀ w, P.dep i w < 1-r
  · exact row_good_case P pl.2.2.1 good
  push Not at good
  let win : ∀ w, P.tested i w → Window P i w :=
    fun w hw => Classical.choice (window_exists hn P pl hr hr' heq hw)
  obtain ⟨w,hw,ξ,T,hξ,hξ',ht,hl,hm,htu,hd,hcost⟩ := trial_selection P pl hr hr' win good
  let b := (win w hw).combo
  obtain ⟨hf,hoff,hwidth⟩ := balance_row b
  refine gain_assembly P pl hr hr' hξ hξ' ht hl hd hf (hoff.trans hm) hwidth ?_
  intro v hv
  exact edge_surplus P (win v hv) pl hr hr' b hξ hξ' ht hl hm htu hd (hcost v hv)

/-- The distance formulation uses the infimum over all invertible affine frames
and all translations of the inner cube. -/
theorem distance_theorem (hn : 1 ≤ n) (hK : IsConvexBody K) (h : cubeDistance K ≤ 3/2) :
    hadwiger K := by
  rcases hn.eq_or_lt with he | he
  · subst n
    exact one_dimensional K hK
  · exact near_of_rows hn hK (distance_attained hK) h (improve_rows he)

/-- Translated cubes. -/
theorem translated (hn : 1 ≤ n) (hK : IsConvexBody K)
    (z : Euc n) (hi : box z (2/3) ⊆ K) (ho : K ⊆ Q n) :
    hadwiger K :=
  distance_theorem hn hK (distance_small hi ho)

/-- Concentric cubes. -/
theorem centered (hn : 1 ≤ n) (hK : IsConvexBody K)
    (hi : box (0 : Euc n) (2/3) ⊆ K) (ho : K ⊆ Q n) :
    hadwiger K :=
  translated hn hK 0 hi ho

/-- A half-cube enlarged by the closed one-norm ball of radius 0.29. -/
theorem half (hn : 1 ≤ n) (hK : IsConvexBody K)
    (hi : thickHalf n 0.29 ⊆ K) (ho : K ⊆ Q n) :
    hadwiger K :=
  half_of_centered hn hK hi ho (fun hc => centered hn hK hc ho)

theorem sandwich_iff_distance (hK : IsConvexBody K) :
    (∃ (G : Euc n ≃ᵃ[ℝ] Euc n) (z : Euc n),
      box z (2/3) ⊆ G '' K ∧ G '' K ⊆ Q n) ↔ cubeDistance K ≤ 3/2 := by
  constructor
  · rintro ⟨G,z,hi,ho⟩
    apply distance_le_of_inner hK (by norm_num) (G := G) (z := z) _ ho
    simpa [show ((3/2 : ℝ)⁻¹) = 2/3 by norm_num] using hi
  intro h
  obtain ⟨hd,G,z,hi,ho⟩ := distance_attained hK
  have hr : 2/3 ≤ (cubeDistance K)⁻¹ :=
    (le_inv_comm₀ (by norm_num) (by linarith)).mpr (by norm_num; linarith)
  exact ⟨G,z,(box_zero_mono hr _).trans hi,ho⟩

end NearCube
