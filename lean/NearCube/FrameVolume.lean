-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FrameExpansion
public import NearCube.FrameAutomorphism

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open MeasureTheory
variable {n : ℕ}

theorem frame_volume (G : Euc n ≃ᵃ[ℝ] Euc n) (S : Set (Euc n)) :
    volume (G '' S) = ENNReal.ofReal |(frameMatrix G).det| * volume S := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let L : Euc n →ₗ[ℝ] Euc n := G.linear.toLinearMap
  have ht : G '' S = (fun y => y + -G 0) ⁻¹' (L '' S) := by
    ext y
    change (∃ x ∈ S, G x = y) ↔ ∃ x ∈ S, L x = y + -G 0
    refine exists_congr fun x => and_congr_right fun _ => ?_
    rw [frame_linear, ← sub_eq_add_neg, eq_sub_iff_add_eq]
    rfl
  have he : LinearMap.toMatrix e e L = frameMatrix G := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change G.linear (EuclideanSpace.basisFun (Fin n) ℝ j) i = _
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [ht,measure_preimage_add_right, Measure.addHaar_image_linearMap,
    ← LinearMap.det_toMatrix e, he]

end NearCube
