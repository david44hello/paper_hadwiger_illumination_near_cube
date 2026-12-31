-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.Window

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem row_good_case (P : Representatives K r) (hK : K ⊆ Q n)
    (h : ∀ w, P.dep i w < 1-r) :
    ∃ (g : Euc n →ₗ[ℝ] ℝ) (b : ℝ), (∀ x ∈ K, |g x + b| ≤ 1) ∧
        ∀ w, r < signedVertex w i * (g (P.pts w) + b) := by
  let g : Euc n →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨g, 0, ?_, ?_⟩
  · intro x hx
    change |x i + 0| ≤ 1
    rw [add_zero]
    have hb := reflected_bound (fun _ => true) (hK hx) i
    rwa [reflected_abs] at hb
  · intro w
    change r < signedVertex w i * (P.pts w i + 0)
    rw [add_zero]
    have hw := h w
    change 1 - signedVertex w i * P.pts w i < 1 - r at hw
    linarith only [hw]

end NearCube
