-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Enclosure

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem cube_change (n : ℕ) : ∃ G : Euc n ≃ᵃ[ℝ] Euc n,
    G '' unitCube n = Q n ∧ ∀ w, G (cubeCorner w) = signedVertex w := by
  let b : Euc n := WithLp.toLp 2 fun _ => (1:ℝ)
  let G : Euc n ≃ᵃ[ℝ] Euc n :=
    AffineEquiv.homothetyUnitsMulHom b (Units.mk0 (2:ℝ) (by norm_num))
  have he (x : Euc n) (i : Fin n) : G x i = 2 * (x i - 1) + 1 := by
    unfold G
    rw [AffineEquiv.coe_homothetyUnitsMulHom_apply,AffineMap.homothety_apply]
    rfl
  refine ⟨G,?_,?_⟩
  · ext y
    obtain ⟨x,rfl⟩ := G.surjective y
    rw [G.injective.mem_set_image]
    change (∀ i, x i ∈ Icc (0:ℝ) 1) ↔ ∀ i, |G x i - 0| ≤ 1
    refine forall_congr' fun i => ?_
    rw [he,abs_le,mem_Icc]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  · intro w
    ext i
    rw [he]
    cases h : w i <;> norm_num [cubeCorner,signedVertex,h]

end NearCube
