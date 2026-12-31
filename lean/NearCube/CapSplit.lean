-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Sampling
public import NearCube.SlabData
public import NearCube.CapZero

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r s k j : ℕ} {p : ℝ}

theorem cap_split (w : Fin n → ℝ) (t : ℝ) (hr : 1 ≤ r) (hn : r ≤ n) :
    weightCount w t ≤ hammingVolume n (r-1) +
      ∑ j ∈ Finset.range (n-r+1),
        ((Finset.univ.powersetCard (r+j)).filter fun A : Sample n => sampleSum w A < t).card := by
  let F := fun i : ℕ => (Finset.univ.powersetCard i).filter fun A : Sample n =>
    sampleSum w A < t
  have hs : (Finset.univ.filter fun A : Sample n => sampleSum w A < t) ⊆
      (Finset.range (n+1)).biUnion F := by
    intro A ha
    have hc : A.card ≤ n := by simpa using Finset.card_le_univ A
    refine Finset.mem_biUnion.mpr ⟨A.card,Finset.mem_range.mpr (by omega),?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,
      (Finset.mem_filter.mp ha).2⟩
  have hh := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  rw [show n+1 = r+(n-r+1) by omega,Finset.sum_range_add] at hh
  apply hh.trans
  apply Nat.add_le_add_right
  unfold hammingVolume
  rw [Nat.sub_add_cancel hr]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (Finset.card_filter_le _ _)
  rw [Finset.card_powersetCard,Finset.card_fin]

end NearCube
