-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Balance
public import NearCube.Profiles

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

def trialGrid : Finset ℝ := {0, 1, 1/2, 1/3, 2/3}

abbrev Trial (m k : ℕ) := {H : Finset (Fin m) // H.card = k} × Word m × (Fin m → ↥trialGrid)

def trialPoint (H : Finset (Fin m)) (w : Word m) (t : Fin m → ℝ) : Euc m :=
  WithLp.toLp 2 (fun i => if i ∈ H then t i else cubeCorner w i)

def trialContact (H : Finset (Fin m)) (w : Word m) (t : Fin m → ℝ)
    (G : Finset (Fin m)) (v : Word m) : Euc m :=
  WithLp.toLp 2 (fun i => if i ∉ G then cubeCorner v i else
    if i ∈ H then t i else 1 - cubeCorner w i)

def trialWord (d : Euc m) : Word m := fun i => decide (d i < 0)

def trialCoeff (H : Finset (Fin m)) (w : Word m) (a : Coords m) : Coords m :=
  fun i => if i ∈ H then a i else -trialSign w i

def trialBound (H : Finset (Fin m)) (t a : Coords m) : Prop :=
  ∀ i ∈ H, ∀ x ∈ Set.Icc (0:ℝ) 1, a i * (x - t i) ≤ 1

def trialSupports (H : Finset (Fin m)) (w : Word m) (t : Coords m) (F : Set (Euc m)) : Prop :=
  ∀ a, trialBound H t a → ∀ x ∈ F,
    form (trialCoeff H w a) x ≤ form (trialCoeff H w a) (trialPoint H w t)

def trialAgrees (v : Word m) (z : Euc m) : Prop :=
  ∀ i, (z i = 0 → v i = false) ∧ (z i = 1 → v i = true)

def trialHits (D : Word m → Coords m) (k : ℕ) : Prop :=
  ∀ H : Finset (Fin m), H.card = k → ∀ w : Word m, ∀ t : Coords m,
    (∀ i, t i ∈ trialGrid) →
    ∃ v : Word m, trialAgrees v (trialPoint H w t) ∧ ∀ c : Coords m,
      (∀ i ∈ H, 0 ≤ c i ∧ c i * (if v i then t i else 1-t i) ≤ 1) →
      (∑ i ∈ H, (1+c i)*D v i) < 1

def trialWeights (D : Word m → Coords m) : Prop :=
  (∀ v i, 0 < D v i) ∧ (∀ v, ∑ i, D v i = 1)

def tightWeights (D : Word m → Coords m) (k : ℕ) : Prop :=
  ∀ v, ∀ H : Finset (Fin m), H.card = k → (∑ i ∈ H, D v i) < 1/2

end NearCube
