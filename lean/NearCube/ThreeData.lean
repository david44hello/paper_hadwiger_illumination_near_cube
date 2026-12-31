-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FaceBound
public import NearCube.FrameData
public import NearCube.EdgeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {d : ℕ}

abbrev Triple := Fin 3
abbrev Prism (d : ℕ) := Euc d × Euc 3

def fromCorner (w : Word 3) (z : Euc 3) (j : Triple) : ℝ :=
  if w j then 1-z j else z j

def cornerPlane (w : Word 3) (i : Triple) (z : Euc 3) : ℝ :=
  (∑ j, fromCorner w z j) + fromCorner w z i

def exceptional (K : Set (Prism d)) (w : Word 3) (i : Triple) : Prop :=
  ∀ z ∈ K, 1 ≤ cornerPlane w i z.2

def marked (K : Set (Prism d)) (w : Word 3) : Prop := ∃ i, exceptional K w i

def edgeAt (w : Word 3) (i : Triple) (s : ℝ) : Euc 3 :=
  WithLp.toLp 2 fun j => cubeCorner w j + if j = i then s * diagonal w j else 0

def cutSign (w : Word 3) (i : Triple) : Euc 3 :=
  WithLp.toLp 2 fun j => if j = i then diagonal w j / 2 else diagonal w j

/-- The points associated to the nearer endpoint of an auxiliary edge. -/
def edgeCell (K : Set (Prism d)) (w : Word 3) : Set (Prism d) :=
  {z ∈ frontier K | ∃ (i : Triple) (s t : ℝ) (x : Euc 3),
    s ∈ Icc (0:ℝ) (1/2) ∧ t ∈ Icc (0:ℝ) (1/2) ∧ (z.1,x) ∈ K ∧
    z.2 = t • x + (1-t) • edgeAt w i s}

def coordEval (a : Coords 3) (w : Word 3) (z : Euc 3) : ℝ :=
  ∑ j, a j * fromCorner w z j

def edgeBound (a : Coords 3) (i : Triple) (s : ℝ) : Prop :=
  ∀ j, (∑ l, max (a l) 0) - s * a i ≤ |a j|

def specialForm (a : Coords 3) (i : Triple) (s : ℝ) : Prop :=
  s = 1/2 ∧ ∃ L : ℝ, 0 < L ∧ ∀ j, a j = if j = i then 2*L else -L

def liftTest {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K X : Set E) (v u : E) : Prop :=
  ∀ z ∈ X, ∀ f : E →ₗ[ℝ] ℝ, IsOutwardNormal K z f →
    f v ≤ 0 ∧ (f v = 0 → f u < 0)

theorem edge_zero (w : Word 3) (i : Triple) : edgeAt w i 0 = cubeCorner w := by
  ext j
  simp [edgeAt]

end NearCube
