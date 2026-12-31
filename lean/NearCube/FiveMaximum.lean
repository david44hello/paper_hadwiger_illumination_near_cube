-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FiveSort
public import NearCube.FiveScore
public import NearCube.FivePattern
public import NearCube.FiveLocal

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem five_maximum {f : Coords 5} (h : fiveWeights f) :
    shiftScore f ≤ 20 ∧ (shiftScore f = 20 → ∃ a e, shiftPattern f a e) := by
  obtain ⟨σ,hs⟩ := five_sort h
  rw [five_score σ hs]
  obtain ⟨hu,he⟩ := five_local hs
  exact ⟨by omega, fun ht => ⟨_,_,five_pattern σ (he (by omega))⟩⟩

end NearCube
