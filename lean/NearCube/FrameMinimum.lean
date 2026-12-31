-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FrameVolume
public import NearCube.FramePermutation
public import NearCube.DetBound
public import NearCube.ContainerTest
public import NearCube.DenseBounds
public import NearCube.DenseAxis

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

/-- The norming estimates couple opposite signs and force the only equality
case in the volume comparison to be a symmetry of the cube. -/
theorem rich_container (hn : 1 ≤ n) (ho : K ⊆ Q n) (hr : rich K) :
    uniqueContainer K (Q n) := by
  apply container_of_det ho frame_volume
  intro G hg
  have hh (i : Fin n) : onSigns (frameMatrix G i) (G 0 i) K := by
    intro w hw
    rw [← frame_expansion]
    have ht := hg (mem_image_of_mem G hw) i
    simpa using ht
  have ha (i : Fin n) := dense_axis hn hr (hh i)
  obtain ⟨hd,he⟩ := det_bound (frameMatrix G) (fun i => (ha i).1)
  refine ⟨hd,fun h => frame_permutation G (fun i => (ha i).2 (he h i)) (frame_expansion G)⟩

theorem unit_unique_example (hn : 1 ≤ n) : uniqueContainer (Q n) (Q n) :=
  rich_container hn (Subset.refl _) (outer_rich n)

end NearCube
