-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ClosedVertex
public import NearCube.ClosedGroups
public import NearCube.ThreeLift

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Prism n)} {b : Word n} {v : Word 3}

theorem closed_prism (hn : 1 ≤ n) (h : faceHyp 1 (unitCube n) K)
    (hmiss : (cubeCorner b,cubeCorner v) ∉ K) :
    illuminationNumber K < 2^(n+3) := by
  obtain ⟨L,hl,hL⟩ := closed_vertex (by decide) h (cubeCorner_mem_unitCube b) hmiss
  let R : Set (Prism n) := {p | ∀ a ∈ L, ¬ Illuminates K a p}
  have hc : IsClosed R := by
    simp only [R,Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      (isOpen_illuminated_points K v).isClosed_compl
  let G := Prod.fst '' (K ∩ R)
  have hG : IsCompact G := (h.2.1.isCompact.inter_right hc).image continuous_fst
  have ho : G ⊆ unitCube n := by
    rintro _ ⟨p,⟨hp,_⟩,rfl⟩
    exact (h.2.2.1 hp).1
  have hb : cubeCorner b ∉ G := by
    rintro ⟨⟨p,z⟩,⟨hp,hz⟩,he⟩
    change p = cubeCorner b at he
    subst p
    obtain ⟨d,hd,hlit⟩ := hL _ hp
    exact hz _ hd hlit
  let S := Finset.univ.erase b
  obtain ⟨C,u,hC,hcov,hu⟩ := other_groups hn hG ho hb
  have hex (w : ↥S) := three_group h (hC w) (hu w)
  choose f hf using hex
  let W := Finset.univ.image (fun p : ↥S × Word 3 => f p.1 p.2)
  have hW : IlluminatesSet K (L ∪ W) (frontier K) := by
    intro p hp
    by_cases hr : p ∈ R
    · obtain ⟨w,hw⟩ := hcov p.1 ⟨p,⟨h.2.1.frontier_subset hp,hr⟩,rfl⟩
      obtain ⟨x,hx⟩ := hf w _ hp hw
      exact ⟨_,Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(w,x),Finset.mem_univ _,rfl⟩),hx⟩
    change ¬ ∀ d ∈ L, ¬ Illuminates K d p at hr
    push Not at hr
    obtain ⟨d,hd,ht⟩ := hr
    exact ⟨d,Finset.mem_union_left _ hd,ht⟩
  have hcard : W.card ≤ S.card * 2^3 := by
    exact Finset.card_image_le.trans_eq (by simp [Word])
  have hs : S.card + 1 = 2^n := by
    simpa [S,Word] using Finset.card_erase_add_one (Finset.mem_univ b)
  apply lt_of_le_of_lt ((minLights_le_of_illuminatesSet hW).trans (Finset.card_union_le _ _))
  rw [pow_add,← hs]
  omega

end NearCube
