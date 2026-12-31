-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FarHalfThick

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

theorem axial_eq (i : Fin n) (t : ℝ) (y : Euc n) :
    y + EuclideanSpace.single i t ∈ box (EuclideanSpace.single i t) (1/2) ↔
      y ∈ box (0 : Euc n) (1/2) := by
  simp [box]

theorem axial_inside (n : ℕ) (a : ℝ) : axialCubes n a ⊆ thickHalf n a := by
  rintro x ⟨i,t,ht,hx⟩
  refine ⟨x - EuclideanSpace.single i t,fun j => ?_,?_⟩
  · simpa using hx j
  simp [EuclideanSpace.single,abs_ite,ht]

theorem axial_center {a : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hy : y ∈ box 0 (1/2)) : y ∈ convexHull ℝ (axialCubes n a) := by
  let i : Fin n := ⟨0,hn⟩
  have h (t : ℝ) (ht : |t| = a) : y + EuclideanSpace.single i t ∈ convexHull ℝ (axialCubes n a) :=
    subset_convexHull ℝ _ ⟨i,t,ht,(axial_eq i t y).mpr hy⟩
  have hm := (convex_convexHull ℝ (axialCubes n a)) (h a (abs_of_pos ha))
    (h (-a) (by simp [abs_of_pos ha])) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have he : EuclideanSpace.single i (-a) = -EuclideanSpace.single i a := by
    ext j; by_cases hj : j = i <;> simp [EuclideanSpace.single,hj]
  rwa [he,show (1/2:ℝ) • (y + EuclideanSpace.single i a) +
    (1/2:ℝ) • (y + -EuclideanSpace.single i a) = y by module] at hm

end NearCube
