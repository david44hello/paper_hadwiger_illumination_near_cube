-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SevenExtend

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {X Y Z U V W T : Finset (Word 7)} {x y z w h : Word 7}

local infixl:65 " ⊕₇ " => wordShift

theorem seven_enlarge (hc : cliqueSeven Z) (hz : Z.Nonempty) :
    ∃ U, spaceSeven U ∧ ∃ z, Z ⊆ translateSeven U z := by
  obtain ⟨z,hz⟩ := hz
  obtain ⟨U,hU,hs⟩ := seven_extend (seven_clique_shift hc z)
    (seven_mem.mpr (by simpa using hz))
  exact ⟨U,hU,z,fun _ h => seven_mem.mpr (hs (Finset.mem_image_of_mem _ h))⟩

theorem seven_same_class (hU : spaceSeven U) (hx : x ∈ translateSeven U z)
    (hy : y ∈ translateSeven U z) : x ⊕₇ y ∈ U := by
  have h := seven_closed hU (seven_mem.mp hx) (seven_mem.mp hy)
  rwa [seven_cancel] at h

theorem seven_two_classes (hU : spaceSeven U) (hW : spaceSeven W)
    (hcard : 4 ≤ (U ∩ W).card) (hz : Z ⊆ translateSeven U z) :
    (classesSeven W Z).card ≤ 2 := by
  let A := translateSeven U z
  let g := translateSeven W
  have hf (s) (hs : s ∈ A.image g) : 4 ≤ (A.filter fun y => g y = s).card := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
    have hi : translateSeven (U ∩ W) x ⊆ (A.filter fun y => g y = g x) := by
      intro y hy
      obtain ⟨hu,hw⟩ := Finset.mem_inter.mp (seven_mem.mp hy)
      have hy' : y ∈ A := by
        apply seven_mem.mpr
        have hh := seven_closed hU (seven_mem.mp hx) hu
        rwa [seven_assoc,shift_cancel] at hh
      exact Finset.mem_filter.mpr ⟨hy',(seven_coset_eq hW hw).symm⟩
    have ht := Finset.card_le_card hi
    rw [seven_size] at ht
    exact hcard.trans ht
  have he := Finset.card_eq_sum_card_fiberwise (s := A) (t := A.image g) (f := g)
    (fun _ => Finset.mem_image_of_mem _)
  have hb := (Finset.sum_le_sum hf).trans_eq he.symm
  rw [Finset.sum_const,smul_eq_mul,show A.card = 8 from (seven_size U z).trans hU.2.2] at hb
  exact (Finset.card_le_card (Finset.image_mono g hz)).trans (by change (A.image g).card ≤ 2; omega)

theorem seven_major (hX : familySeven X) (hx : 5 ≤ X.card) (hh : singularSeven h) :
    ∃ W, spaceSeven W ∧ h ∈ W ∧ (classesSeven W X).card ≤ 3 := by
  obtain ⟨Z,hz,hc,hsize,_⟩ := seven_core hX hx
  obtain ⟨U,hU,z,hu⟩ := seven_enlarge hc (Finset.card_pos.mp (by omega))
  obtain ⟨W,hW,hw,_,hcard⟩ := seven_replace hU hh
  have hl := seven_two_classes hU hW hcard hu
  have hs : classesSeven W X ⊆ classesSeven W Z ∪ classesSeven W (X \ Z) := by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
    by_cases h : x ∈ Z
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hx,h⟩))
  have hle := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hh' : (classesSeven W (X \ Z)).card ≤ (X \ Z).card := Finset.card_image_le
  rw [Finset.card_sdiff_of_subset hz] at hh'
  exact ⟨W,hW,hw,by omega⟩

end NearCube
