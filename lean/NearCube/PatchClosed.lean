-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

private lemma patch_orthant_closed (w : Word n) :
    IsClosed {x : Euc n | orthant w x} := by
  have heq : {x : Euc n | orthant w x} =
      ⋂ j : Fin n, {x : Euc n | 0 ≤ signedVertex w j * x j} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, orthant, reflectAt]
  rw [heq]
  refine isClosed_iInter fun j => ?_
  let L : Euc n →ₗ[ℝ] ℝ :=
    { toFun := fun x => x j
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro c x
        rfl }
  have hj : Continuous (fun x : Euc n => x j) :=
    L.continuous_of_finiteDimensional
  exact isClosed_le continuous_const (continuous_const.mul hj)

private lemma patch_orthants_closed (S : Finset (Word n)) :
    IsClosed {x : Euc n | ∃ v ∈ S, orthant v x} := by
  have heq : {x : Euc n | ∃ v ∈ S, orthant v x} =
      ⋃ v : ↥S, {x : Euc n | orthant v.val x} := by
    ext x
    constructor
    · rintro ⟨v, hv, hx⟩
      exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hx⟩
    · intro hx
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
      exact ⟨v.val, v.property, hv⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun v => patch_orthant_closed v.val

private lemma patch_miss_closed (K : Set (Euc n)) (u : Euc n) :
    IsClosed {x : Euc n | ¬ Illuminates K u x} :=
  (isOpen_illuminated_points K u).isClosed_compl

private lemma patch_blocks_closed (K : Set (Euc n)) (w : Word n)
    (i j : Fin n) (A h : ℝ) :
    IsClosed {x : Euc n | blocksTest K w x i j A h} :=
  patch_miss_closed K (inward w (singleTest i j A h))

private lemma patch_localMiss_closed (K : Set (Euc n)) (w : Word n)
    (i : Fin n) (A h B g : ℝ) :
    IsClosed {x : Euc n | localMiss K w x i A h B g} := by
  have heq : {x : Euc n | localMiss K w x i A h B g} =
      (⋂ j : Fin n, ⋂ (_ : j ≠ i),
        {x : Euc n | blocksTest K w x i j A h} ∩
        {x : Euc n | blocksTest K (flipAt w i) x i j B g}) ∩
      (⋂ v ∈ patch w i, ⋂ (_ : hammingDist v w ≥ 2),
        ⋂ (_ : hammingDist v (flipAt w i) ≥ 2),
          {x : Euc n | ¬ Illuminates K (diagonal v) x}) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, localMiss]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact (patch_blocks_closed K w i j A h).inter
      (patch_blocks_closed K (flipAt w i) i j B g)
  · refine isClosed_iInter fun v => isClosed_iInter fun _ => ?_
    refine isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact patch_miss_closed K (diagonal v)

theorem patch_closed (hK : IsConvexBody K) (w : Word n) (i : Fin n) (A h B g : ℝ) :
    IsCompact (residualSet K w i A h B g) := by
  have hf : IsClosed (frontier K) := isClosed_frontier
  have hs : IsClosed (sector K (patch w i)) :=
    hf.inter (patch_orthants_closed (patch w i))
  have hr : IsClosed (residualSet K w i A h B g) :=
    hs.inter (patch_localMiss_closed K w i A h B g)
  exact hK.isCompact.of_isClosed_subset hr
    (fun _ hx => hK.frontier_subset hx.1.1)

end NearCube
