-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {a b : Coords m} {v w : Word m}
  {i : Fin m} {A : Finset (Word m)}

theorem preferred_loss (hz : z ∈ unitCube m) (ha : prefers a v) :
    loss a z = ∑ i, |a i| * edgeGap v z i := by
  unfold loss
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 : 0 ≤ z j := (hz j).1
  have h1 : z j ≤ 1 := (hz j).2
  have hj := ha j
  unfold edgeGap
  cases hv : v j with
  | false =>
    have ht : trialSign v j = 1 := by simp [trialSign, hv]
    rw [ht] at hj
    have hle : a j ≤ 0 := by linarith [abs_nonneg (a j)]
    have hc : cubeCorner v j = 0 := by simp [cubeCorner, hv]
    rw [hc, sub_zero, max_eq_right hle, abs_of_nonpos hle, abs_of_nonneg h0]
    ring
  | true =>
    have ht : trialSign v j = -1 := by simp [trialSign, hv]
    rw [ht] at hj
    have hge : 0 ≤ a j := by linarith [abs_nonneg (a j)]
    have hc : cubeCorner v j = 1 := by simp [cubeCorner, hv]
    rw [hc, max_eq_left hge, abs_of_nonneg hge, abs_of_nonpos (sub_nonpos.mpr h1)]
    ring

theorem preferred_vertex (a : Coords m) : ∃ v, prefers a v := by
  refine ⟨fun j => decide (0 < a j), fun j => ?_⟩
  by_cases h : 0 < a j
  · simp [trialSign, h, abs_of_pos h]
  · have hle : a j ≤ 0 := not_lt.mp h
    simp [trialSign, h, abs_of_nonpos hle]

theorem preferred_edge_loss (hz : z ∈ unitCube m) (ha : prefers a v) (he : edgePoint v i z) :
    loss a z = |a i| * edgeGap v z i := by
  rw [preferred_loss hz ha]
  refine Finset.sum_eq_single i ?_ ?_
  · intro j _ hji
    simp [edgeGap, he.2 j hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end NearCube
