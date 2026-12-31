-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FrameExpansion

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

theorem halfBand.box_subset (h : halfBand K) : box (0 : Euc n) (1/2) ⊆ K :=
  (subset_union_left.trans (subset_convexHull ℝ _)).trans h.1

theorem halfBand.cross_subset (h : halfBand K) : crossBall n ⊆ K :=
  (subset_union_right.trans (subset_convexHull ℝ _)).trans h.1

theorem linear_row (G : Euc n ≃ᵃ[ℝ] Euc n) (x : Euc n) (i : Fin n) :
    form (frameMatrix G i) x = G.linear x i := by
  have h := frame_expansion G x i
  rw [frame_linear] at h
  exact (add_right_cancel h).symm

def inverseRow (G : Euc n ≃ᵃ[ℝ] Euc n) (μ : ℝ) (i : Fin n) : Coords n :=
  fun j => μ * frameMatrix G.symm i j

theorem inverse_row (G : Euc n ≃ᵃ[ℝ] Euc n) (μ : ℝ) (i : Fin n) (x : Euc n) :
    form (inverseRow G μ i) x = μ * G.symm.linear x i := by
  rw [← linear_row,form_apply,form_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

theorem trace_row (G : Euc n ≃ᵃ[ℝ] Euc n) (μ : ℝ) (i : Fin n) :
    (∑ j, inverseRow G μ i j * frameMatrix G j i) = μ := by
  change form (inverseRow G μ i) (G.linear (EuclideanSpace.single i (1:ℝ))) = _
  rw [inverse_row]
  change μ * G.linear.symm (G.linear (EuclideanSpace.single i (1:ℝ))) i = _
  simp

theorem forward_row_bound (ho : G '' K ⊆ Q n) (hx : x ∈ K) (hn : -x ∈ K) (i : Fin n) :
    |G.linear x i| ≤ 1 := by
  have h1 := ho (mem_image_of_mem G hx) i
  have h2 := ho (mem_image_of_mem G hn) i
  rw [frame_linear] at h1 h2
  rw [map_neg] at h2
  change |G.linear x i + G 0 i - 0| ≤ 1 at h1
  change |-G.linear x i + G 0 i - 0| ≤ 1 at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

theorem forward_entry (h : halfBand K) (ho : G '' K ⊆ Q n) (i j : Fin n) :
    |frameMatrix G i j| ≤ 1 := by
  apply forward_row_bound ho _ _ i <;> apply h.cross_subset <;>
    simp [crossBall,EuclideanSpace.single,Pi.single_apply,abs_ite]

end NearCube
