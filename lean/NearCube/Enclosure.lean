-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PatchData
public import NearCube.CubeBasics

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open MeasureTheory

variable {n : ℕ}

def omissions (K : Set (Euc n)) : Finset (Word n) :=
  Finset.univ.filter (fun w => signedVertex w ∉ K)

def rich (K : Set (Euc n)) : Prop :=
  ∀ i : Fin n, normsRows (omissions K)ᶜ i 0.60

def onSigns (u : Coords n) (b : ℝ) (K : Set (Euc n)) : Prop :=
  ∀ w : Word n, signedVertex w ∈ K → |form u (signedVertex w) + b| ≤ 1

def axisRow (a : Coords n) : Prop :=
  ∃ i, |a i| = 1 ∧ ∀ j, j ≠ i → a j = 0

def frameMatrix (G : Euc n ≃ᵃ[ℝ] Euc n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => G.linear (EuclideanSpace.single j (1:ℝ)) i

end NearCube
