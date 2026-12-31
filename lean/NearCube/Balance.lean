-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Translation

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

/-- Coordinates for a real linear functional on Euclidean space. -/
def form (a : Coords n) : Euc n →ₗ[ℝ] ℝ where
  toFun x := ∑ l, a l * x l
  map_add' x y := by
    change (∑ l, a l * (x l + y l)) = _ + _
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' s x := by
    change (∑ l, a l * (s * x l)) = s * ∑ l, a l * x l
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem form_apply (a : Coords n) (x : Euc n) : form a x = ∑ l, a l * x l := rfl

def offNorm (i : Fin n) (a : Coords n) : ℝ := ∑ l ∈ Finset.univ.erase i, |a l|

def normals (K X : Set (Euc n)) : Set (Coords n) :=
  {a | ‖a‖ = 1 ∧ ∃ x ∈ X, ∀ y ∈ K, form a y ≤ form a x}

/-- The coefficients include their positive weights. -/
structure Balance (K X : Set (Euc n)) (i : Fin n) where
  size : ℕ
  pts : Fin size → Euc n
  cov : Fin size → Coords n
  mem : ∀ j, pts j ∈ X
  support : ∀ j, ∀ y ∈ K, form (cov j) y ≤ form (cov j) (pts j)
  zero_sum : ∀ l, ∑ j, cov j l = 0
  positive : ∑ j, max (cov j i) 0 = 1
  negative : ∑ j, max (-cov j i) 0 = 1

namespace Balance

variable {K X : Set (Euc n)} {i : Fin n}

def cost (b : Balance K X i) : ℝ := ∑ j, form (b.cov j) (b.pts j)

def mass (b : Balance K X i) : ℝ := ∑ j, offNorm i (b.cov j)

def row (b : Balance K X i) : Coords n :=
  fun l => ∑ j, if 0 < b.cov j i then b.cov j l else 0

def residue (b : Balance K X i) (f : Coords n) : ℝ :=
  ∑ j, offNorm i (fun l => b.cov j l - b.cov j i * f l)

end Balance

theorem form_zero (n : ℕ) (x : Euc n) : form 0 x = 0 := by
  simp [form_apply]

end NearCube
