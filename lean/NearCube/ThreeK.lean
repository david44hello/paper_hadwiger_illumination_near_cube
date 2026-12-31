-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeForces
public import NearCube.ParityUniversal
public import NearCube.FaceBound

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k d : ℕ}

theorem parity_formula (v : Word m) :
    paritySign v = (-1:ℝ) ^ (Finset.univ.filter fun j => v j = true).card := by
  have h (i) : diagonal v i = if v i then (-1:ℝ) else 1 := by
    change -(if v i then (1:ℝ) else -1) = _
    cases v i <;> norm_num
  rw [paritySign]
  simp only [h,← Finset.prod_filter,Finset.prod_const]

/-- The perturbation can be made on any single coordinate, including the first. -/
theorem three_k_parity (hk : 2 ≤ k) (hm : m = 3*k) (p : Fin m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, universal (faceFamily m k) (Finset.univ.image (bias p ε)) ∧
      (Finset.univ.image (bias p ε)).card = 2^m := by
  apply parity_of_edges hk hm _ p
  intro H hH y a hj i hi v
  exact edge_forces hk hm hH hj hi v

theorem product_equal (hd : 1 ≤ d) (hk : 2 ≤ k) (hm : m = 3*k)
    {B : Set (Euc d)} {K : Set (Euc d × Euc m)} (h : faceHyp k B K) :
    illuminationNumber K ≤ 2^m * illuminationNumber B := by
  let p : Fin m := ⟨0,by omega⟩
  obtain ⟨ε,hu,hc⟩ := (three_k_parity hk hm p).exists
  rw [← hc]
  exact lift_faces hd (by omega) (by omega) h hu

end NearCube
