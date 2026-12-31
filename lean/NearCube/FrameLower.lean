-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem vertices_lower {n : ℕ} (hn : 1 ≤ n) {F : Set (Euc n)}
    (h : IsConvexBody F) (hF : F ⊆ unitCube n) :
    2^n ≤ illuminationNumber F + (absent F).card := by
  haveI : Nontrivial (Euc n) := by
    refine ⟨⟨cubeCorner (fun _ : Fin n => false),
      cubeCorner (fun _ : Fin n => true), ?_⟩⟩
    intro he
    have hb : false = true :=
      congrFun (cubeCorner_injective n he) ⟨0, hn⟩
    cases hb
  let P : Finset (Word n) := Finset.univ \ absent F
  let A : Finset (Euc n) := P.image (@cubeCorner n)
  have hmem : ∀ w ∈ P, cubeCorner w ∈ F := by
    intro w hw
    have hw' : w ∉ absent F := (Finset.mem_sdiff.mp hw).2
    simpa [absent] using hw'
  have hcard : A.card = 2^n - (absent F).card := by
    dsimp only [A, P]
    rw [Finset.card_image_of_injective _ (cubeCorner_injective n),
      Finset.card_sdiff_of_subset (Finset.subset_univ (absent F))]
    simp [Word, Fintype.card_fun]
  have hc : IsConvexBody (unitCube n) :=
    (witness_unitCube_isConvexBody n).1
  have hfront : (A : Set (Euc n)) ⊆ frontier F := by
    intro x hx
    change x ∈ P.image (@cubeCorner n) at hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    have hext : cubeCorner w ∈ (unitCube n).extremePoints ℝ := by
      rw [unitCube_extremePoints_eq]
      exact ⟨w, rfl⟩
    have hbd := hc.extremePoints_subset_frontier hext
    rw [hc.frontier_eq_sdiff] at hbd
    rw [h.frontier_eq_sdiff]
    exact ⟨hmem w hw, fun hi => hbd.2 (interior_mono hF hi)⟩
  have hle : A.card ≤ illuminationNumber F := by
    apply card_le_illuminationNumber_of_pairwise_antipodal h hfront
    intro x hx y hy hxy
    change x ∈ P.image (@cubeCorner n) at hx
    change y ∈ P.image (@cubeCorner n) at hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    have hvw : v ≠ w := fun he => hxy (congrArg (@cubeCorner n) he)
    obtain ⟨_, _, f, hlt, hf⟩ := unitCube_corners_antipodal hvw
    exact ⟨hmem v hv, hmem w hw, f, hlt, fun z hz => hf z (hF hz)⟩
  rw [hcard] at hle
  omega

end NearCube
