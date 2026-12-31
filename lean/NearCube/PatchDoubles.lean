-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalLight
public import NearCube.PatchNear

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

theorem patch_doubles (hx : localMiss K w x i A h B g)
    (hv : v = w ∨ v = flipAt w i) : doubleMiss K v i x := by
  intro j hj l hl hlj
  obtain ⟨he,hf⟩ := patch_double_bounds v hj hl hlj
  rcases hv with rfl | rfl
  · exact hx.2 _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl he.le⟩) he.ge hf
  · rw [flip_twice] at hf
    exact hx.2 _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr he.le⟩) hf he.ge

theorem patch_reverse (hx : localMiss K w x i A h B g) :
    localMiss K (flipAt w i) x i B g A h := by
  refine ⟨?_,?_⟩
  · intro j hj
    rw [flip_twice]
    exact (hx.1 j hj).symm
  · intro u hu h1 h2
    rw [flip_twice] at h2
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hu
    rw [flip_twice] at h
    exact hx.2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩) h2 h1

end NearCube
