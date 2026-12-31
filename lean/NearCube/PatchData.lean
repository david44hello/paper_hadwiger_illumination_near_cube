-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.Balance

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

/-- The labels used for the two orthants and their radius-two neighborhoods. -/
def patch (w : Word n) (i : Fin n) : Finset (Word n) :=
  Finset.univ.filter fun v => hammingDist v w ≤ 2 ∨ hammingDist v (flipAt w i) ≤ 2

def orthant (w : Word n) (x : Euc n) : Prop := ∀ j, 0 ≤ reflectAt w x j

def sector (K : Set (Euc n)) (A : Finset (Word n)) : Set (Euc n) :=
  {x ∈ frontier K | ∃ w ∈ A, orthant w x}

def failed (K : Set (Euc n)) (w : Word n) (i : Fin n) : Prop :=
  ∀ V : Finset (Euc n), V.card < (patch w i).card →
    ∃ x ∈ sector K (patch w i), ∀ v ∈ V, ¬ Illuminates K v x

def pairs (G : Finset (Word n)) (i : Fin n) : Finset (Word n) :=
  G.filter fun w => w i = true ∧ flipAt w i ∈ G

def normsRows (G : Finset (Word n)) (i : Fin n) (β : ℝ) : Prop :=
  ∀ u : Coords n, u i = 0 → ∃ w ∈ pairs G i, β * offNorm i u ≤ form u (signedVertex w)

def nearPoints (K : Set (Euc n)) (G : Finset (Word n)) (p : Word n → Euc n)
    (γ : ℝ) : Prop := ∀ w ∈ G, p w ∈ K ∧ ∀ j, depth w (p w) j ≤ γ

def trapped (X : Set (Euc n)) (p : Word n → Euc n) (i : Fin n) (w : Word n)
    (η q : ℝ) : Prop :=
  (∀ x ∈ X, ∀ j, j ≠ i → 0 ≤ depth w x j ∧ depth w x j ≤ η) ∧
  ∀ f : Coords n, f i = 1 → offNorm i f ≤ q → ∀ x ∈ X,
    form f (p (flipAt w i)) ≤ form f x ∧ form f x ≤ form f (p w)

def rowGap (p : Word n → Euc n) (i : Fin n) (w : Word n) (f : Coords n) : ℝ :=
  form f (p w) - form f (p (flipAt w i))

theorem pair_mem {G : Finset (Word n)} {i : Fin n} {w : Word n} (hw : w ∈ pairs G i) :
    w ∈ G ∧ w i = true ∧ flipAt w i ∈ G := Finset.mem_filter.mp hw

end NearCube
