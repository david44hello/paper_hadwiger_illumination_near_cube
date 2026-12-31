-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)}
  {x z : Euc m} {v u : Word m} {i j : Fin m} {A : Finset (Word m)}

theorem slice_open_edges (hK : Convex ℝ K)
    (he : ∀ b : Word n, meetsOpenEdges (sliceAt K (cubeCorner b))) :
    ∀ p ∈ unitCube n, meetsOpenEdges (sliceAt K p) := by
  intro p hp w i
  let S : Set (Euc n) :=
    {q | ∃ x ∈ sliceAt K q, x i ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ j, j ≠ i → x j = cubeCorner w j}
  have hS : Convex ℝ S := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    rcases hq₁ with ⟨x₁, hx₁K, hx₁i, hx₁j⟩
    rcases hq₂ with ⟨x₂, hx₂K, hx₂i, hx₂j⟩
    have hx₁ : (q₁, x₁) ∈ K := hx₁K
    have hx₂ : (q₂, x₂) ∈ K := hx₂K
    refine ⟨a • x₁ + b • x₂, ?_, ?_, ?_⟩
    · change (a • q₁ + b • q₂, a • x₁ + b • x₂) ∈ K
      simpa using hK hx₁ hx₂ ha hb hab
    · change a * x₁ i + b * x₂ i ∈ Set.Ioo (0 : ℝ) 1
      rcases eq_or_lt_of_le ha with h0 | ha'
      · have hb1 : b = 1 := by linarith
        rw [← h0, hb1]
        simpa using hx₂i
      · refine ⟨?_, ?_⟩
        · have h1 : 0 < a * x₁ i := mul_pos ha' hx₁i.1
          have h2 : 0 ≤ b * x₂ i := mul_nonneg hb (le_of_lt hx₂i.1)
          linarith
        · have h1 : a * x₁ i < a * 1 := mul_lt_mul_of_pos_left hx₁i.2 ha'
          have h2 : b * x₂ i ≤ b * 1 := mul_le_mul_of_nonneg_left (le_of_lt hx₂i.2) hb
          linarith
    · intro j hj
      change a * x₁ j + b * x₂ j = cubeCorner w j
      rw [hx₁j j hj, hx₂j j hj]
      calc a * cubeCorner w j + b * cubeCorner w j
          = (a + b) * cubeCorner w j := by ring
        _ = cubeCorner w j := by rw [hab, one_mul]
  have hverts : (unitCube n).extremePoints ℝ ⊆ S := by
    intro q hq
    rw [unitCube_extremePoints_eq] at hq
    rcases hq with ⟨b, rfl⟩
    exact he b w i
  have hsub : unitCube n ⊆ S := by
    rw [← (unitCube_isPolytope n).convexHull_extremePoints]
    exact convexHull_min hverts hS
  exact hsub hp

end NearCube
