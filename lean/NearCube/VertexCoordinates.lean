-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CubeGraph
public import NearCube.ContainerPull
public import NearCube.FrameExpansion

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {P K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}

private theorem edge_pull (G : Euc n ≃ᵃ[ℝ] Euc n) {x y : Euc n}
    (h : edgeSegment (G '' P) (G x) (G y)) : edgeSegment P x y := by
  obtain ⟨hne,f,hf⟩ := h
  refine ⟨fun he => hne (congrArg G he),f.comp G.linear.toLinearMap,?_⟩
  have hs : G '' segment ℝ x y = segment ℝ (G x) (G y) := image_segment ℝ G.toAffineMap x y
  have he (u v : Euc n) : f (G u) ≤ f (G v) ↔ f (G.linear u) ≤ f (G.linear v) := by
    rw [frame_linear G u,frame_linear G v,map_add,map_add,add_le_add_iff_right]
  ext v
  rw [← G.injective.mem_set_image (s := segment ℝ x y),hs,← hf]
  constructor
  · rintro ⟨hv,hm⟩
    refine ⟨mem_image_of_mem G hv,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact (he u v).mpr (hm u hu)
  · rintro ⟨hv,hm⟩
    exact ⟨G.injective.mem_set_image.mp hv,fun u hu => (he u v).mp
      (hm _ (mem_image_of_mem G hu))⟩

theorem edge_transport (G : Euc n ≃ᵃ[ℝ] Euc n) (x y : Euc n) :
    edgeSegment P x y ↔ edgeSegment (G '' P) (G x) (G y) := by
  refine ⟨fun h => edge_pull G.symm ?_,edge_pull G⟩
  simpa only [img_cancel,AffineEquiv.symm_apply_apply] using h

def cornerMap (h : coordinatesOn G P) (w : Word n) : vertSet P := by
  refine ⟨G.symm (cubeCorner w),?_⟩
  change G.symm (cubeCorner w) ∈ P.extremePoints ℝ
  rw [← G.injective.mem_set_image,coordinates_extreme h,G.apply_symm_apply]
  exact mem_range_self w

def vertexCoordinates (h : coordinatesOn G P) : Word n ≃ vertSet P :=
  Equiv.ofBijective (cornerMap h) (by
    constructor
    · intro u v he
      exact cubeCorner_injective n (G.symm.injective (congrArg Subtype.val he))
    · intro x
      have hx : G x.val ∈ range (@cubeCorner n) := by
        rw [← coordinates_extreme h]
        exact mem_image_of_mem G x.property
      obtain ⟨w,hw⟩ := hx
      refine ⟨w,Subtype.ext ?_⟩
      change G.symm (cubeCorner w) = x.val
      rw [hw,G.symm_apply_apply])

theorem vertex_adj (h : coordinatesOn G P) (v w : Word n) :
    (polytopeGraph P).Adj (vertexCoordinates h v) (vertexCoordinates h w) ↔
      hammingDist v w = 1 := by
  change edgeSegment P (G.symm (cubeCorner v)) (G.symm (cubeCorner w)) ↔ _
  rw [edge_transport G,AffineEquiv.apply_symm_apply,AffineEquiv.apply_symm_apply,
    show G '' P = unitCube n from h, cube_edge_iff]

end NearCube
