-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PatchData
public import NearCube.SupportCoords

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

/-- Inner support bound for either of the two neighborhoods. -/
def supportedCore (K : Set (Euc n)) (r a : ℝ) : Prop :=
  ∀ (w : Word n) (x : Euc n) (u : Coords n),
    (∀ y ∈ K, ∑ l, (depth w x l - depth w y l)*u l ≤ 0) →
    ∀ j, r * (∑ l, |u l|) + a * |u j| ≤ ∑ l, (1-depth w x l)*u l

def singleTest (i j : Fin n) (A h : ℝ) : Coords n :=
  fun l => if l = j then -h else if l = i then 1-A else 1

def blocksTest (K : Set (Euc n)) (w : Word n) (x : Euc n) (i j : Fin n)
    (A h : ℝ) : Prop :=
  ¬ Illuminates K (inward w (singleTest i j A h)) x

def localMiss (K : Set (Euc n)) (w : Word n) (x : Euc n) (i : Fin n)
    (A h B g : ℝ) : Prop :=
  (∀ j, j ≠ i → blocksTest K w x i j A h ∧ blocksTest K (flipAt w i) x i j B g) ∧
  ∀ v ∈ patch w i, hammingDist v w ≥ 2 → hammingDist v (flipAt w i) ≥ 2 →
    ¬ Illuminates K (diagonal v) x

def residualSet (K : Set (Euc n)) (w : Word n) (i : Fin n)
    (A h B g : ℝ) : Set (Euc n) :=
  {x ∈ sector K (patch w i) | localMiss K w x i A h B g}

def guardStep (K : Set (Euc n)) (w : Word n) (x : Euc n) (i j : Fin n)
    (r A δ : ℝ) : Prop :=
  ∀ y ∈ K, ∀ T : ℝ, 0 ≤ T →
    let D := fun l => depth w x l + T * (depth w x l - depth w y l)
    r - δ ≤ D j → D j ≤ r →
    (∀ l, l ≠ j → let s := if l = i then A else 0
      s-r < D l ∧ D l ≤ s+r) → False

def fixedLocal (K : Set (Euc n)) (w : Word n) (p : Euc n) (r : ℝ) : Prop :=
  p ∈ K ∧ (∀ j, depth w p j < r) ∧ ∀ j, guardStep K w p j j r 0 0

def strongLocal (K : Set (Euc n)) (w : Word n) (p : Euc n) (r A γ : ℝ) : Prop :=
  fixedLocal K w p r ∧ ∀ j, depth w p j ≤ γ ∧ guardStep K w p j j r 0 A

/-- Either a centered box of radius 1/√2 or a half cube enlarged in the one-norm. -/
def modelParams (r a A h δ γ η C q β : ℝ) : Prop :=
  (r = 1/Real.sqrt 2 ∧ a = 0 ∧ A = 0.18 ∧ h = 0.34 ∧ δ = 0.07 ∧
    γ = 0.36 ∧ η = 0.393 ∧ C = 1.35 ∧ q = 0.575 ∧ β = 0.70) ∨
  (r = 1/2 ∧ a = 0.316 ∧ A = 0.147 ∧ h = 0.315 ∧ δ = 0.001 ∧
    γ = 0.269 ∧ η = 0.369 ∧ C = 1.33 ∧ q = 0.584 ∧ β = 0.60)

theorem root_interval : (0.7071:ℝ) < 1/Real.sqrt 2 ∧ 1/Real.sqrt 2 < 0.7072 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> nlinarith

end NearCube
