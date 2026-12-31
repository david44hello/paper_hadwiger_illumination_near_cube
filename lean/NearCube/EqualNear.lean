-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EqualData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {H : Finset (Fin m)} {y : Euc m} {b v : Word m}
  {u : Coords m} {a : Word m → Coords m}

theorem near_outer (hy : y ∈ unitCube m) (he : atEnds H b y) :
    (∃ v, outerMatch H b v ∧ nearby y v) ∧
      ((∀ i ∈ H, y i = 1/2) → ∀ v, outerMatch H b v → nearby y v) := by
  have corner (w : Word m) (i : Fin m) :
      cubeCorner w i = (if w i then (1 : ℝ) else 0) := rfl
  constructor
  · obtain ⟨w, hw⟩ := nearest_exists hy
    refine ⟨w, ?_, hw⟩
    intro i hi
    have h := hw i
    rw [he i hi] at h
    simp only [corner] at h
    revert h
    cases b i <;> cases w i <;> norm_num
  · intro h v hv i
    by_cases hi : i ∈ H
    · rw [h i hi, corner]
      cases v i <;> norm_num
    · norm_num [he i hi, corner, hv i hi]

end NearCube
