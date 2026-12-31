-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Enclosure

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

theorem frame_linear (G : Euc n ≃ᵃ[ℝ] Euc n) (x : Euc n) :
    G x = G.linear x + G 0 := by
  simpa only [vadd_eq_add, add_zero] using (G.map_vadd 0 x)

theorem frame_expansion (G : Euc n ≃ᵃ[ℝ] Euc n) (x : Euc n) (i : Fin n) :
    G x i = form (frameMatrix G i) x + G 0 i := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let p : Euc n →ₗ[ℝ] ℝ :=
    { toFun := fun z => z i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hx : (∑ j, x j • EuclideanSpace.single j (1:ℝ)) = x := by
    simpa [e, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_apply] using e.sum_repr x
  rw [frame_linear,form_apply]
  change p (G.linear x) + _ = _ + _
  congr 1
  conv_lhs => rw [← hx,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,map_smul,smul_eq_mul,mul_comm]; rfl

end NearCube
