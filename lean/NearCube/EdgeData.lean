-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Translation
public import NearCube.Ordinary

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

def smallPerturb (r ε : ℝ) : Prop :=
  2/3 ≤ r ∧ r < 1 ∧ 0 < ε ∧ ε < 1-r ∧ ε < 1/100

def trim (r A ε : ℝ) : ℝ := (1 - ε / (2*(1-r))) * A

def perturbed (w : Word n) (z : Euc n) (r : ℝ) (i j : Fin n) (A ε : ℝ) : Coords n :=
  fun l => if l = j then -((2-r-depth w z l)/(1-ε) + ε^2)
    else depth w z l - (if l = i then trim r A ε else 0)

/-- Away from the edge the signs in N are reversed relative to w. -/
def plain (w : Word n) (z : Euc n) (r ε : ℝ) (N : Finset (Fin n)) : Coords n :=
  fun l => if l ∈ N then -(2-r-depth w z l+ε^2) else depth w z l-r+ε^2

def endpointCell (w : Word n) (z : Euc n) (r : ℝ) (i : Fin n) (ε : ℝ) (x : Euc n) : Prop :=
  depth w x i ≤ r+(1-r)*depth w z i ∧ ∀ l, l ≠ i → depth w x l ≤ r+2*ε^2

/-- Tests for both neighbors of the same outside coordinate. -/
def missesAt (K : Set (Euc n)) (w : Word n) (z : Euc n) (r : ℝ) (i : Fin n)
    (A ε : ℝ) (x : Euc n) : Prop :=
  ∀ j, j ≠ i → ¬ Illuminates K (inward w (perturbed w z r i j A ε)) x

def missesPlain (K : Set (Euc n)) (w : Word n) (z : Euc n) (r : ℝ) (i : Fin n)
    (ε : ℝ) (x : Euc n) : Prop :=
  ∀ N : Finset (Fin n), i ∉ N → 2 ≤ N.card →
    ¬ Illuminates K (inward w (plain w z r ε N)) x

def cluster (K : Set (Euc n)) (w : Word n) (z : Euc n) (r : ℝ)
    (i : Fin n) (A : ℝ) : Set (Euc n) :=
  {x ∈ frontier K | endpointCell w z r i 0 x ∧ missesAt K w z r i A 0 x ∧
    missesAt K (flipAt w i) z r i (2*(1-r)-A) 0 x}

def edgeLimits (K : Set (Euc n)) (w : Word n) (z : Euc n) (r : ℝ) (i : Fin n)
    (A : ℝ) : Set (Euc n) :=
  cluster K w z r i A ∪ cluster K (flipAt w i) z r i (2*(1-r)-A)

theorem flip_twice (w : Word n) (i : Fin n) : flipAt (flipAt w i) i = w := by
  simp [flipAt]

theorem no_perturbation (w : Word n) (z : Euc n) (r : ℝ) (i j : Fin n) (A : ℝ) :
    perturbed w z r i j A 0 = edgeTest w z r i j A := by
  funext l
  simp [perturbed, edgeTest, trim]

theorem step_box {K : Set (Euc n)} {x z : Euc n} {r t : ℝ} {w : Word n} {m : Coords n}
    (hin : box z r ⊆ K) (hx : x ∈ frontier K) (ht : 0 < t)
    (h : ∀ l, |depth w z l - depth w x l - t * m l| < r) : Illuminates K (inward w m) x := by
  have hy : x + t • inward w m ∈ interior K := by
    apply interior_mono hin
    apply strict_box_mem_interior
    intro l
    have he : depth w z l - depth w x l - t * m l =
        signedVertex w l * ((x + t • inward w m) l - z l) := by
      change (1 - signedVertex w l * z l) - (1 - signedVertex w l * x l) - t * m l =
        signedVertex w l * (x l + t * -(signedVertex w l * m l) - z l)
      change (1 - (if w l then 1 else -1) * z l) - (1 - (if w l then 1 else -1) * x l)
        - t * m l = (if w l then 1 else -1) * (x l + t * -((if w l then 1 else -1) * m l) - z l)
      split <;> ring
    have hsign : |signedVertex w l| = 1 := by
      change |(if w l then (1 : ℝ) else -1)| = 1
      split <;> norm_num
    simpa only [he, abs_mul, hsign, one_mul] using h l
  refine ⟨?_, t, ht, hy⟩
  intro he
  exact hx.2 (by simpa [he] using hy)

end NearCube
