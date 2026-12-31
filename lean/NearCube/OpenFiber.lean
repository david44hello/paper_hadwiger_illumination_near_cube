-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenResolve
public import NearCube.OpenRetained
public import NearCube.OpenTransfer

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)}
  {x z : Euc m} {v u : Word m} {i j : Fin m} {A : Finset (Word m)}

theorem open_fiber_list (hm : 3 ≤ m) (hc : IsCompact F) (hv : Convex ℝ F)
    (ho : F ⊆ unitCube m) (he : meetsOpenEdges F) (ha : A ⊆ absent F)
    (hs : separated 2 A) (hn : ∀ v ∉ A, hasNeighbor A v) :
    ∃ D, positiveList F A D := by
  obtain ⟨ρ,δ,p,q,P,π,h⟩ := configure hm (edge_body hm hc hv ho he) ho he ha hs hn
  exact ⟨fun u => inwardAt u (planWeights A F P π δ u),fun u => ⟨_,plan_pos h u,rfl⟩,
    fun _ hz => plan_cover h hz⟩

theorem open_fiber (hm : 3 ≤ m) (hc : IsCompact F) (hv : Convex ℝ F)
    (ho : F ⊆ unitCube m) (he : meetsOpenEdges F) (ha : A ⊆ absent F)
    (hs : separated 2 A) (hn : ∀ v ∉ A, hasNeighbor A v) :
    illuminationNumber F + A.card ≤ 2^m := by
  obtain ⟨D,hD⟩ := open_fiber_list hm hc hv ho he ha hs hn
  have hl : IlluminatesSet F (Aᶜ.image D) (frontier F) := by
    intro z hz
    obtain ⟨v,hv',hd⟩ := hD.2 z ((edge_body hm hc hv ho he).frontier_subset hz)
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hv'),hd⟩
  apply le_trans (Nat.add_le_add ((minLights_le_of_illuminatesSet hl).trans
    Finset.card_image_le) (le_refl _))
  rw [Finset.card_compl_add_card]
  simp [Word]

end NearCube
