-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Enclosure

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

theorem coordinates_absent (G : Euc n ≃ᵃ[ℝ] Euc n) (w : Word n) :
    w ∈ absent (G '' K) ↔ G.symm (cubeCorner w) ∉ K := by
  simp only [absent,Finset.mem_filter,Finset.mem_univ,true_and]
  exact not_congr (by
    constructor
    · rintro ⟨x,hx,he⟩
      rwa [← he,G.symm_apply_apply]
    · exact fun hx => ⟨_,hx,G.apply_symm_apply _⟩)

theorem coordinates_extreme {G : Euc n ≃ᵃ[ℝ] Euc n} {P : Set (Euc n)}
    (h : coordinatesOn G P) :
    G '' P.extremePoints ℝ = range (@cubeCorner n) := by
  rw [← unitCube_extremePoints_eq, ← h]
  ext y
  obtain ⟨x,rfl⟩ := G.surjective y
  have hseg (u v : Euc n) : G '' openSegment ℝ u v = openSegment ℝ (G u) (G v) :=
    image_openSegment ℝ G.toAffineMap u v
  rw [G.injective.mem_set_image, mem_extremePoints, mem_extremePoints, G.injective.mem_set_image]
  refine and_congr_right fun hx => ?_
  constructor
  · intro he
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ hs
    rw [← hseg,G.injective.mem_set_image] at hs
    have hh := he u hu v hv hs
    exact ⟨congrArg G hh.1,congrArg G hh.2⟩
  · intro he u hu v hv hs
    have hh := he _ (Set.mem_image_of_mem G hu) _ (Set.mem_image_of_mem G hv)
      (by rw [← hseg]; exact Set.mem_image_of_mem G hs)
    exact ⟨G.injective hh.1,G.injective hh.2⟩

end NearCube
