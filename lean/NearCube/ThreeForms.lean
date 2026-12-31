-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ThreeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {d : ℕ} {K : Set (Prism d)} {B : Set (Euc d)}
  {w : Word 3} {i j : Triple} {s t : ℝ} {a : Coords 3}
  {z : Prism d} {u : Euc d} {x : Euc 3} {f : Prism d →ₗ[ℝ] ℝ}

theorem three_forms (f : Prism d →ₗ[ℝ] ℝ) (w : Word 3) :
    ∃ a : Coords 3, (∀ x : Euc 3, ∀ b : Euc d,
      f (b,x) = f (b,cubeCorner w) + coordEval a w x) ∧
      f (0,diagonal w) = ∑ j, a j ∧
      ∀ i, f (0,cutSign w i) = (∑ j, a j) - a i/2 := by
  let c : Coords 3 := fun i => f (0,EuclideanSpace.single i 1)
  let a : Coords 3 := fun i => c i * diagonal w i
  have hx (x : Euc 3) : f (0,x) = ∑ j, c j * x j := by
    let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have he : (∑ j, x j • EuclideanSpace.single j (1:ℝ)) = x := by
      simpa [e, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_apply] using e.sum_repr x
    have hp : (∑ j, x j • ((0,EuclideanSpace.single j 1) : Prism d)) = (0,x) := by
      apply Prod.ext
      · simp [Fin.sum_univ_three]
      · simpa [Fin.sum_univ_three] using he
    rw [← hp,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]
  refine ⟨a,?_,hx _,?_⟩
  · intro x b
    have he : ((b,x) : Prism d) = (b,cubeCorner w) + ((0,x-cubeCorner w) : Prism d) := by
      ext <;> simp
    rw [he,map_add,hx,coordEval]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change c j * (x j - cubeCorner w j) = _
    cases hw : w j <;> simp [a,diagonal,signedVertex,fromCorner,cubeCorner,hw] <;> ring
  · intro i
    rw [hx,← Finset.add_sum_erase _ (fun j => c j * cutSign w i j) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ a (Finset.mem_univ i)]
    have ht : (∑ j ∈ Finset.univ.erase i, c j * cutSign w i j) =
        ∑ j ∈ Finset.univ.erase i, a j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [cutSign,WithLp.ofLp_toLp,(Finset.mem_erase.mp hj).1,ite_false,a]
    rw [ht]
    change c i * (if i = i then diagonal w i / 2 else diagonal w i) + _ = _
    rw [ite_eq_left rfl]
    simp only [a]; ring

end NearCube
