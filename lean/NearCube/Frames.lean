-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Examples
public import NearCube.CornerHull

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

/-- Both endpoints are attained in every coordinate. -/
def tight (K : Set (Euc n)) : Prop :=
  ∀ i : Fin n, (∃ x ∈ K, x i = 1) ∧ ∃ y ∈ K, y i = -1

/-- An affine frame whose inverse-coordinate ranges have been normalized. -/
def placed (K : Set (Euc n)) (z : Euc n) (r : ℝ) : Prop :=
  IsConvexBody K ∧ box z r ⊆ K ∧ K ⊆ Q n ∧ tight K

/-- A linear functional with its coordinate translation, already normalized to [-1,1]. -/
def betterRows (K : Set (Euc n)) (r : ℝ) : Prop :=
  ∃ p : Word n → Euc n, (∀ w, p w ∈ K) ∧
    ∀ i : Fin n, ∃ (f : Euc n →ₗ[ℝ] ℝ) (b : ℝ),
      (∀ x ∈ K, |f x + b| ≤ 1) ∧ ∀ w, r < signedVertex w i * (f (p w) + b)

/-- The length gain required of the trial coordinate, in terms of its endpoint error. -/
def endpointBoost (ξ : ℝ) : ℝ :=
  if ξ = 0 then 4 else 0.58 + 0.066 / ξ

theorem placed_cube (n : ℕ) : placed (Q n) 0 1 := by
  refine ⟨outer_body _, Set.Subset.rfl, Set.Subset.rfl, ?_⟩
  intro i
  refine ⟨⟨signedVertex (fun _ => true), ?_, rfl⟩,
    signedVertex (fun _ => false), ?_, rfl⟩
  · intro j
    change |(1 : ℝ) - 0| ≤ 1
    norm_num
  · intro j
    change |(-1 : ℝ) - 0| ≤ 1
    norm_num

end NearCube
