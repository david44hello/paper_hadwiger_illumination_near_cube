-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Core.Parallelotope

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n d m : ℕ}

def endpointDist (u : ℝ) : ℝ := min u (1-u)

end NearCube
