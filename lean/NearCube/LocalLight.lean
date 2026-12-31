-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

/-- A sufficient condition for an inward step in the centered model. -/
def boxLights (K : Set (Euc n)) (r : ℝ) : Prop :=
  ∀ (w : Word n) (x : Euc n), x ∈ frontier K → ∀ (m : Coords n) (t : ℝ),
    0 < t → (∀ l, |reflectAt w x l - t*m l| < r) → Illuminates K (inward w m) x

/-- A sufficient condition for an inward step in the enlarged half cube. -/
def crossLights (K : Set (Euc n)) : Prop :=
  ∀ (w : Word n) (x : Euc n), x ∈ frontier K → ∀ (m : Coords n) (t : ℝ),
    0 < t → overflow (reflectAt w x) m t < 0.316 → Illuminates K (inward w m) x

def firstBox (r h : ℝ) : Prop := 2*r-1 < h ∧ h ≤ 1

def boxParams (r A h : ℝ) : Prop := (A = 0 ∧ firstBox r h) ∨ (A = 0.18 ∧ h = 0.34)

def crossParams (A h B g : ℝ) : Prop :=
  (A = 0 ∧ h = 0.316 ∧ B = 0.23 ∧ g = 0.341) ∨
  (A = 0.23 ∧ h = 0.341 ∧ B = 0 ∧ g = 0.316) ∨
  (A = 0.147 ∧ h = 0.315 ∧ B = 0.147 ∧ g = 0.315)

def otherEndLight (w : Word n) (i : Fin n) (g : ℝ) :=
  inward w (singleTest i i 0 g)

def nearestOnly (K : Set (Euc n)) (A h B g : ℝ) : Prop :=
  ∀ (w : Word n) (i : Fin n) (x : Euc n), x ∈ residualSet K w i A h B g →
    orthant w x ∨ orthant (flipAt w i) x

def doubleMiss (K : Set (Euc n)) (v : Word n) (i : Fin n) (x : Euc n) : Prop :=
  ∀ j, j ≠ i → ∀ l, l ≠ i → l ≠ j →
    ¬ Illuminates K (diagonal (flipAt (flipAt v j) l)) x

theorem centered_lights {K : Set (Euc n)} {r : ℝ}
    (hin : box (0:Euc n) r ⊆ K) : boxLights K r := by
  intro w x hx m t ht hs
  refine step_box hin hx ht ?_
  intro l
  have hz : reflectAt w (0:Euc n) l = 0 := by simp [reflectAt]
  simpa [depth,hz] using hs l

end NearCube
