-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Frames
public import NearCube.HalfMiss

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

/-- Depth from a signed facet, measured in the coordinates of the outer cube. -/
def depth (w : Word n) (x : Euc n) (j : Fin n) : ℝ := 1 - reflectAt w x j

/-- The limiting inward magnitudes of the light at the j-neighbor.
The test for the designated end itself uses j = i. -/
def edgeTest (w : Word n) (z : Euc n) (r : ℝ) (i j : Fin n) (A : ℝ) : Coords n :=
  fun l => if l = j then depth w z l - (2-r)
    else depth w z l - (if l = i then A else 0)

/-- A necessary condition on an unserved point x. Subtracting (1-t)y models
interpolation with a point of the body. The interval for coordinate i
is shifted by A. -/
def barrier (K : Set (Euc n)) (w : Word n) (r : ℝ)
    (i j : Fin n) (A : ℝ) (x : Euc n) : Prop :=
  ∀ y ∈ K, ∀ t : ℝ, 0 < t → t ≤ 1 →
    let D := fun l => depth w x l - (1-t) * depth w y l
    2*(1-r)*t ≤ D j → D j ≤ r*t →
    (∀ l, l ≠ j → let a := if l = i then A else 0
      (a-r)*t < D l ∧ D l ≤ (a+r)*t) → False

/-- The fixed tests are the same for every incident edge. -/
def fixedPointAt (K : Set (Euc n)) (w : Word n) (r : ℝ) (p : Euc n) : Prop :=
  p ∈ K ∧ (∀ l, depth w p l < r) ∧ ∀ j, barrier K w r j j 0 p

/-- Tests at a point left by the second list after taking limits. -/
def limited (K : Set (Euc n)) (w : Word n) (r : ℝ) (i : Fin n)
    (A : ℝ) (x : Euc n) : Prop :=
  x ∈ K ∧ (∀ l, l ≠ i → depth w x l < r) ∧
    ∀ j, j ≠ i → barrier K w r i j A x

theorem depth_in_cube {K : Set (Euc n)} (h : K ⊆ Q n) {x : Euc n}
    (hx : x ∈ K) (w : Word n) (l : Fin n) :
    0 ≤ depth w x l ∧ depth w x l ≤ 2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (reflected_bound w (h hx) l)
  unfold depth
  constructor <;> linarith

theorem opposite_depth (w : Word n) (x : Euc n) (i : Fin n) :
    depth w x i + depth (flipAt w i) x i = 2 := by
  change (1 - (if w i then 1 else -1) * x i) +
    (1 - (if flipAt w i i then 1 else -1) * x i) = 2
  simp only [flipAt, Function.update_self]
  cases w i <;> norm_num <;> ring

theorem equal_depth {i j : Fin n} (h : j ≠ i) (w : Word n) (x : Euc n) :
    depth (flipAt w i) x j = depth w x j := by
  simp [depth, reflectAt, signedVertex, flipAt, Function.update_of_ne h]

theorem depth_at_facet {K : Set (Euc n)} (ht : tight K) (w : Word n) (j : Fin n) :
    ∃ y ∈ K, depth w y j = 0 := by
  obtain ⟨⟨x,hx,he⟩,y,hy,he'⟩ := ht j
  by_cases h : w j
  · exact ⟨x,hx,by simp [depth,reflectAt,signedVertex,h,he]⟩
  · exact ⟨y,hy,by simp [depth,reflectAt,signedVertex,h,he']⟩

end NearCube
