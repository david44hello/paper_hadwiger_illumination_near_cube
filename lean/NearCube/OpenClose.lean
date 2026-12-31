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

theorem open_close (hz : z ∈ unitCube m) (hp : prefers a v) (hl : 0 < loss a z)
    (hs : ∀ i, loss a z < |a i|)
    (he : loss a z = ∑ i, |a i| * edgeGap v z i) :
    (∑ i, edgeGap v z i) < 1 ∧ trialAgrees v z := by
  have hnonneg : ∀ j : Fin m, 0 ≤ edgeGap v z j := fun j =>
    abs_nonneg (z j - cubeCorner v j)
  have hex : ∃ j : Fin m, 0 < edgeGap v z j := by
    by_contra h
    have hzero : ∑ j : Fin m, |a j| * edgeGap v z j = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hj0 : edgeGap v z j = 0 :=
        le_antisymm (not_lt.mp fun hlt => h ⟨j, hlt⟩) (hnonneg j)
      rw [hj0, mul_zero]
    rw [hzero] at he
    linarith
  have hmul : loss a z * ∑ j : Fin m, edgeGap v z j < loss a z := by
    obtain ⟨j₀, hj₀⟩ := hex
    calc
      loss a z * ∑ j : Fin m, edgeGap v z j
          = ∑ j : Fin m, loss a z * edgeGap v z j := by rw [Finset.mul_sum]
      _ < ∑ j : Fin m, |a j| * edgeGap v z j :=
          Finset.sum_lt_sum
            (fun j _ => mul_le_mul_of_nonneg_right (hs j).le (hnonneg j))
            ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_right (hs j₀) hj₀⟩
      _ = loss a z := he.symm
  have hsum : (∑ j : Fin m, edgeGap v z j) < 1 := by
    by_contra hge
    have h1 : 1 ≤ ∑ j : Fin m, edgeGap v z j := not_lt.mp hge
    have h2 : loss a z * 1 ≤ loss a z * ∑ j : Fin m, edgeGap v z j :=
      mul_le_mul_of_nonneg_left h1 hl.le
    linarith
  refine ⟨hsum, ?_⟩
  have hcorner : ∀ j : Fin m, cubeCorner v j = if v j then (1 : ℝ) else 0 := by
    intro j
    simp [cubeCorner]
  intro j
  have hle : edgeGap v z j ≤ ∑ k : Fin m, edgeGap v z k :=
    Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ j)
  have hgap : edgeGap v z j < 1 := lt_of_le_of_lt hle hsum
  rw [edgeGap, hcorner j] at hgap
  constructor
  · intro hz0
    revert hgap
    cases v j with
    | false =>
      intro _
      rfl
    | true =>
      intro hgap
      simp [hz0] at hgap
  · intro hz1
    revert hgap
    cases v j with
    | false =>
      intro hgap
      simp [hz1] at hgap
    | true =>
      intro _
      rfl

end NearCube
