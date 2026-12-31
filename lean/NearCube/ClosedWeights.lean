-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ClosedArrows

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {v u c : Word m}
  {i j : Fin m} {a : Coords m} {δ : ℝ}

variable {π : Word m → Fin m}

def singleWeights (F : Set (Euc m)) (c : Word m) (π : Word m → Fin m) (δ : ℝ)
    (u : Word m) : Coords m :=
  if cubeCorner u ∈ F then fun i => if flipAt u i = c then δ else 1
  else fun i => if i = π u then 1 else δ

def singleLights (F : Set (Euc m)) (c : Word m) (π : Word m → Fin m) (δ : ℝ)
    (u : Word m) := inwardAt u (singleWeights F c π δ u)

theorem single_positive (hd : 0 < δ) (u : Word m) (i : Fin m) :
    0 < singleWeights F c π δ u i := by unfold singleWeights; split_ifs <;> positivity

theorem single_heavy (hπ : ∀ v, v ≠ c → flipAt v (π v) ≠ c) (hu : u ≠ c) :
    singleWeights F c π δ u (π u) = 1 := by
  unfold singleWeights
  split <;> simp [hπ u hu]

theorem corner_light (hm : 3 ≤ m) (hF : F ∈ faceFamily m 1) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hu : cubeCorner u ∈ F) : Illuminates F (singleLights F c π δ u) (cubeCorner u) := by
  let A := flipsInto u {c}
  have hA : A.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => flip_bit_inj u ?_
    exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hi).2).trans
      (Finset.mem_singleton.mp (Finset.mem_filter.mp hj).2).symm
  have he : singleLights F c π δ u = light u A δ := by
    ext j
    simp [singleLights,singleWeights,hu,inwardAt,trialSign,light,A,flipsInto]
  rw [he]
  refine lit_retained le_rfl (by omega) hF hu (le_refl 0) (by norm_num) hu
    (cubeCorner_mem_unitCube u) (by simp) (fun j => by simp) hd hd' ?_
  have h3 := depth_remove (cubeCorner_mem_unitCube u) A
  have hv (j : Fin m) : endpointDist (cubeCorner u j) = 0 := by
    cases h : u j <;> norm_num [endpointDist,cubeCorner,h]
  rw [depth_empty] at h3
  simp only [hv,sub_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h3
  have h4 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h5 : (A.card:ℝ) ≤ 1 := by exact_mod_cast hA
  norm_num
  by_cases h : A.card = 0
  · rw [h,Nat.cast_zero] at h3 ⊢
    linarith
  have hp : (0:ℝ) < A.card := by positivity
  linarith [mul_pos hp hd]

end NearCube
