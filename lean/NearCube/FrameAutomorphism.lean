-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ContainerPull

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open MeasureTheory
variable {n : ℕ} {K P : Set (Euc n)}

theorem frame_auto (h : uniqueContainer K P)
    (hvol : ∀ (G : Euc n ≃ᵃ[ℝ] Euc n) (S : Set (Euc n)),
      volume (G '' S) = ENNReal.ofReal |(frameMatrix G).det| * volume S)
    (G : Euc n ≃ᵃ[ℝ] Euc n) (hG : G '' K = K) : G '' P = P := by
  have ht : uniqueContainer (G '' K) (G '' P) := by
    apply container_pull G.symm (hvol _)
    simpa only [img_cancel] using h
  rw [hG] at ht
  exact container_unique ht h

end NearCube
