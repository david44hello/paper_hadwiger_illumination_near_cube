-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Sampling

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r s k j : ℕ} {p : ℝ}

theorem cap_hits (L : Sample n) (hs : s ≤ k) (hk : k ≤ n) :
    ((Finset.univ.powersetCard k).filter fun A : Sample n => s ≤ (A ∩ L).card).card ≤
      L.card.choose s * (n-s).choose (k-s) := by
  let G := fun U : Sample n =>
    ((Finset.univ \ U).powersetCard (k-s)).image fun V => U ∪ V
  have h1 : ((Finset.univ.powersetCard k).filter fun A : Sample n => s ≤ (A ∩ L).card)
      ⊆ (L.powersetCard s).biUnion G := by
    intro A ha
    obtain ⟨hA,hc⟩ := Finset.mem_filter.mp ha
    obtain ⟨U,hU,hu⟩ := Finset.exists_subset_card_eq hc
    have hu1 : U ⊆ A := hU.trans Finset.inter_subset_left
    have hu2 : U ⊆ L := hU.trans Finset.inter_subset_right
    refine Finset.mem_biUnion.mpr ⟨U,Finset.mem_powersetCard.mpr ⟨hu2,hu⟩,?_⟩
    refine Finset.mem_image.mpr ⟨A \ U,Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · exact fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩
    · rw [Finset.card_sdiff_of_subset hu1,hu,(Finset.mem_powersetCard.mp hA).2]
    · exact Finset.union_sdiff_of_subset hu1
  apply (Finset.card_le_card h1).trans
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _U ∈ L.powersetCard s, (n-s).choose (k-s) := by
      apply Finset.sum_le_sum
      intro U hU
      apply Finset.card_image_le.trans
      rw [Finset.card_powersetCard,Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_fin,(Finset.mem_powersetCard.mp hU).2]
    _ = _ := by simp [Finset.card_powersetCard]

end NearCube
