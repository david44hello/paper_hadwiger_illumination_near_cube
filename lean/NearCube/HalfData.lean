-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

def reflectAt (w : Word n) (x : Euc n) : Coords n :=
  fun i => signedVertex w i * x i

def inward (w : Word n) (m : Coords n) : Euc n :=
  WithLp.toLp 2 (fun i => -(signedVertex w i * m i))

def overflow (x m : Coords n) (t : ℝ) : ℝ :=
  ∑ j, max (|x j - t * m j| - 1/2) 0

def fails (x m : Coords n) : Prop :=
  ∀ t : ℝ, 0 < t → 0.29 ≤ overflow x m t

def shared (i : Fin n) : Coords n :=
  fun l => if l = i then -0.246 else 1

def neighbor (i j : Fin n) (other : Bool) : Coords n :=
  fun l => if l = i then (if other then -0.55 else 1)
    else if l = j then (if other then -0.4202 else -0.29) else 1

def basicSign (A : Finset (Fin n)) : Coords n :=
  fun l => if l ∈ A then -1 else 1

/-- A is the set of negative signs in coordinates reflected to the designated end. -/
def halfEntry (i : Fin n) (A : Finset (Fin n)) : Coords n :=
  if (A.erase i).card = 0 then shared i
  else if h : (A.erase i).card = 1 then
    neighbor i ((Finset.card_eq_one.mp h).choose) (decide (i ∈ A))
  else basicSign A

def skips (x : Coords n) (i : Fin n) : Prop :=
  fails x (shared i) ∧
    (∀ j, j ≠ i → ∀ b, fails x (neighbor i j b)) ∧
    ∀ A : Finset (Fin n), 2 ≤ (A.erase i).card → fails x (basicSign A)

/-- The inequalities at the two endpoints after all the other cells have been excluded. -/
def endpointTests (x : Coords n) (i : Fin n) : Prop :=
  (∀ j, j ≠ i → 0 ≤ x j) ∧ fails x (shared i) ∧
    ∀ j, j ≠ i → ∀ b, fails x (neighbor i j b)

def trial (i j : Fin n) : Coords n :=
  fun l => if l = j then (if j = i then -0.246 else -0.29) else 1

def pinned (K : Set (Euc n)) (w : Word n) (x : Euc n) (i : Fin n) : Prop :=
  x ∈ frontier K ∧ (∀ l, 1/2 < reflectAt w x l) ∧
    (∀ j, ¬ Illuminates K (inward w (trial i j)) x)

theorem halfEntry_example {n : ℕ} (i : Fin n) :
    halfEntry i ∅ = halfEntry i {i} := by
  simp [halfEntry]

end NearCube
