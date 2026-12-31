-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SevenMinor

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {X Y Z U V W T : Finset (Word 7)} {x y z w h : Word 7}

local infixl:65 " ⊕₇ " => wordShift

theorem seven_pair (hX : familySeven X) (hx : X.card = 4) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ singularSeven (x ⊕₇ y) := by
  obtain ⟨x,hx'⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  have hn : 1 < (X.erase x).card := by rw [Finset.card_erase_of_mem hx',hx]; decide
  obtain ⟨y,hy,z,hz,hyz⟩ := Finset.one_lt_card.mp hn
  obtain ⟨hyx,hy⟩ := Finset.mem_erase.mp hy
  obtain ⟨hzx,hz⟩ := Finset.mem_erase.mp hz
  by_cases h : hammingDist x y < 6
  · exact ⟨x,hx',y,hy,hyx.symm,seven_near hX hx' hy h⟩
  exact ⟨x,hx',z,hz,hzx.symm,seven_near hX hx' hz
    (lt_of_not_ge fun h' => hyz (seven_far_unique hX hy hz (le_of_not_gt h) h'))⟩

theorem seven_small (hX : familySeven X) (hx : X.card ≤ 4) :
    ∃ W, spaceSeven W ∧ (classesSeven W X).card ≤ 3 := by
  obtain ⟨U,hU⟩ := seven_start
  rcases hx.eq_or_lt with h|h
  · obtain ⟨x,hx,y,hy,hne,hs⟩ := seven_pair hX h
    obtain ⟨W,hW,hw,_⟩ := seven_replace hU hs
    have hn : x ⊕₇ y ≠ nullSeven := fun he =>
      hne ((seven_inj x) ((seven_self x).trans he.symm))
    have hg := seven_gain (Finset.Subset.refl X) hW hw hn
    have hp : 0 < (partnersSeven X (x ⊕₇ y)).card := Finset.card_pos.mpr
      ⟨y,Finset.mem_filter.mpr ⟨hy,by rwa [seven_assoc,seven_self,seven_zero]⟩⟩
    exact ⟨W,hW,by omega⟩
  exact ⟨U,hU,Finset.card_image_le.trans (by omega)⟩

theorem seven_choose (hX : familySeven X) (hY : familySeven Y) :
    ∃ W, spaceSeven W ∧ (classesSeven W X).card + (classesSeven W Y).card ≤ 7 := by
  by_cases hx : 5 ≤ X.card
  · obtain ⟨h,hs,hh⟩ := seven_minor hY
    obtain ⟨W,hW,hw,h1⟩ := seven_major hX hx hs
    exact ⟨W,hW,Nat.add_le_add h1 (hh W hW hw)⟩
  by_cases hy : 5 ≤ Y.card
  · obtain ⟨W,hW,_,h1⟩ := seven_major hY hy singular_null
    have h2 : (classesSeven W X).card ≤ X.card := Finset.card_image_le
    exact ⟨W,hW,by omega⟩
  obtain ⟨W,hW,h1⟩ := seven_small hX (by omega)
  have h2 : (classesSeven W Y).card ≤ Y.card := Finset.card_image_le
  exact ⟨W,hW,by omega⟩

end NearCube
