-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ}

def cutNormal (r : Word m → Coords m) (v : Word m) : Coords m :=
  fun i => -trialSign v i / r v i

def cutTip (S : Finset (Word m)) (r : Word m → Coords m) (v : Word m) (i : Fin m) :
    Euc m := cutPoint v i (if v ∈ S then r v i else 0)

def oneNeighbor (T : Finset (Word m)) : Prop :=
  ∀ v : Word m, ∀ i j, flipAt v i ∈ T → flipAt v j ∈ T → i = j

def prescribedRadii (T : Finset (Word m)) (v : Word m) (i : Fin m) : ℝ :=
  if flipAt v i ∈ T then 1/(4*m) else 1/4

end NearCube
