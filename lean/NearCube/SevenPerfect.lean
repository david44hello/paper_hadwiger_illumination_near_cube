-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SevenAvoid

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {X Y Z U V W T : Finset (Word 7)} {x y z w h : Word 7}

local infixl:65 " ⊕₇ " => wordShift

theorem seven_cross (hX : cliqueSeven X) (hx : x ∈ X) (hy : y ∈ translateSeven X onesSeven) :
    3 ≤ hammingDist x y := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
  rw [hammingDist_comm]
  have h := seven_complement u x
  by_cases hn : u = x
  · rw [hn,hammingDist_self] at h
    rw [hn]; omega
  rw [seven_four_dist (hX u hu x hx) hn] at h
  omega

theorem seven_perfect (hc : cliqueSeven X) (hs : X.card = 8) :
    perfectPacking (X ∪ translateSeven X onesSeven) := by
  let Y := translateSeven X onesSeven
  have hY : separated 4 Y := (family_of_clique (seven_clique_shift hc onesSeven)).1
  have hX := (family_of_clique hc).1
  have hd : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h := seven_cross hc hx hy
    simp at h
  have he : (X ∪ Y).card = 16 := by
    rw [Finset.card_union_of_disjoint hd,show Y.card = X.card from seven_size _ _,hs]
  have hp : separated 3 (X ∪ Y) := by
    intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact le_trans (by decide : 3 ≤ 4) (hX _ hx _ hy hne)
    · exact seven_cross hc hx hy
    · rw [hammingDist_comm]; exact seven_cross hc hy hx
    exact le_trans (by decide : 3 ≤ 4) (hY _ hx _ hy hne)
  refine ⟨hp,?_⟩
  have hu : (X ∪ Y).biUnion codeBall = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ,packed_volume hp,he]
    simp [Word]
  intro v
  obtain ⟨u,h1,h2⟩ := Finset.mem_biUnion.mp (show v ∈ (X ∪ Y).biUnion codeBall by simp [hu])
  exact ⟨u,h1,by rw [hammingDist_comm]; exact in_code_ball.mp h2⟩

theorem seven_disjoint (ht : oneNeighbor T) :
    ∃ P : Finset (Word 7), perfectPacking P ∧ Disjoint P T := by
  let X := byParity T false
  let Y := translateSeven (byParity T true) onesSeven
  obtain ⟨W,hW,b,hb,hd⟩ := seven_avoid (family_of_neighbor ht false)
    (seven_flip_family (family_of_neighbor ht true) onesSeven)
  let C := translateSeven W b
  have he (x) (hx : x ∈ C) : oddWord x = false := by
    have hh := seven_singular hW (seven_mem.mp hx)
    rw [singularSeven,seven_dist] at hh
    exact ((seven_parity b x).mpr (by omega)).symm.trans hb
  have hp : perfectPacking (C ∪ translateSeven C onesSeven) :=
    seven_perfect (seven_clique_shift hW.2.1 b) ((seven_size _ _).trans hW.2.2)
  refine ⟨_,hp,Finset.disjoint_left.mpr ?_⟩
  intro x hx hT
  rcases Finset.mem_union.mp hx with hx|hx
  · exact Finset.disjoint_left.mp hd hx (Finset.mem_union_left _ (in_parity.mpr ⟨hT,he x hx⟩))
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have hh := in_parity.mpr (show onesSeven ⊕₇ y ∈ T ∧ oddWord (onesSeven ⊕₇ y) = true from
    ⟨hT,by simp [seven_reverse,he y hy]⟩)
  exact Finset.disjoint_left.mp hd hy (Finset.mem_union_right _ (seven_mem.mpr hh))

end NearCube
