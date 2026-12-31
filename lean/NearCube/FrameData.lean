-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Balance

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

/-- For a support u at x the excess of the cube over the supporting plane. -/
def loss (u : Coords n) (x : Euc n) : ℝ := ∑ i, (max (u i) 0 - u i * x i)

def smallLoss (F : Set (Euc n)) (b : ℕ) : Prop :=
  ∀ x ∈ frontier F, ∀ u : Coords n, u ≠ 0 →
    (∀ y ∈ F, form u y ≤ form u x) → 0 < loss u x →
    ∀ J : Finset (Fin n), J.card ≤ b →
      4 * loss u x < ∑ i ∈ Jᶜ, |u i|

def light (w : Word n) (J : Finset (Fin n)) (δ : ℝ) : Euc n :=
  WithLp.toLp 2 (fun i => (if w i then -1 else 1) * (if i ∈ J then δ else 1))

def nearby (x : Euc n) (v : Word n) : Prop :=
  ∀ i, |x i - cubeCorner v i| ≤ 1/2

def serves (F : Set (Euc n)) (b : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ x ∈ frontier F, ∀ v : Word n, nearby x v →
    ∀ w : Word n, ∀ J : Finset (Fin n), J.card ≤ b →
      (∀ i, v i ≠ w i → i ∈ J ∧ δ/2 < |x i - cubeCorner v i|) →
      Illuminates F (light w J δ) x

theorem nearest_exists {x : Euc n} (hx : x ∈ unitCube n) :
    ∃ v : Word n, nearby x v := by
  refine ⟨fun i => decide (1/2 < x i),?_⟩
  intro i
  obtain ⟨hl,hu⟩ := hx i
  change |x i - (if decide (1/2 < x i) then 1 else 0)| ≤ 1/2
  by_cases h : 1/2 < x i
  · simp only [decide_eq_true h, ite_true, abs_le]; constructor <;> linarith
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, abs_le]; constructor <;> linarith

end NearCube
