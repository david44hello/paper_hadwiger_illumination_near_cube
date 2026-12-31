-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FrameData
public import NearCube.EdgeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

def outerMatch (H : Finset (Fin m)) (b v : Word m) : Prop :=
  ∀ i ∉ H, v i = b i

def atEnds (H : Finset (Fin m)) (b : Word m) (y : Euc m) : Prop :=
  ∀ i ∉ H, y i = cubeCorner b i

/-- All the forms have a common contact point on each face on the low side. -/
def joint (k : ℕ) (y : Euc m) (a : Word m → Coords m) : Prop :=
  ∀ H : Finset (Fin m), H.card = k → ∀ v : Word m, ∃ x ∈ unitCube m,
    (∀ i ∉ H, x i = cubeCorner v i) ∧ ∀ w, form (a w) x ≤ form (a w) y

/-- Normalize by the value lost at the auxiliary point. -/
def scaleForm (k : ℕ) (y : Euc m) (u : Coords m) : Coords m :=
  ((k:ℝ) / loss u y) • u

def shape (H : Finset (Fin m)) (v : Word m) (u : Coords m) : Prop :=
  (∀ i ∈ H, 1 ≤ u i * diagonal v i) ∧
  (∀ i ∉ H, |u i| = 1) ∧ form u (diagonal v) = 0

def exactShape (H : Finset (Fin m)) (v : Word m) (u : Coords m) : Prop :=
  ∀ i, u i * diagonal v i = if i ∈ H then 2 else -1

theorem diagonal_entry (v : Word m) (i : Fin m) :
    diagonal v i = 1 ∨ diagonal v i = -1 := by
  change -(if v i then (1:ℝ) else -1) = 1 ∨ -(if v i then (1:ℝ) else -1) = -1
  cases v i <;> simp

theorem loss_eq (u : Coords m) (x : Euc m) :
    loss u x = (∑ i, max (u i) 0) - form u x := by
  simp [loss, form_apply, Finset.sum_sub_distrib]

end NearCube
