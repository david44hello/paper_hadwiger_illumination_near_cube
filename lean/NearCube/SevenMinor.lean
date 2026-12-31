-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SevenClasses
public import NearCube.CodeShared

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {X Y Z U V W T : Finset (Word 7)} {x y z w h : Word 7}

local infixl:65 " ⊕₇ " => wordShift

def partnersSeven (Z : Finset (Word 7)) (h : Word 7) :=
  Z.filter fun x => h ⊕₇ x ∈ Z

theorem seven_partners (hU : spaceSeven U) (hz : Z ⊆ translateSeven U z) :
    ∃ h, singularSeven h ∧ h ≠ nullSeven ∧
      Z.card * (Z.card-1) ≤ 7*(partnersSeven Z h).card := by
  let B := U.erase nullSeven
  have hb : B.card = 7 := by rw [show B = U.erase nullSeven from rfl,
    Finset.card_erase_of_mem hU.1,hU.2.2]
  obtain ⟨h,hh,hmax⟩ := Finset.exists_max_image B (fun h => (partnersSeven Z h).card)
    (Finset.card_pos.mp (by omega))
  obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hh
  have he (x) (hx : x ∈ Z) : Z.card-1 ≤ (B.filter fun y => y ⊕₇ x ∈ Z).card := by
    have hsub : translateSeven (Z.erase x) x ⊆ B.filter (fun y => y ⊕₇ x ∈ Z) := by
      intro y hy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hun,huz⟩ := Finset.mem_erase.mp hu
      have hn : x ⊕₇ u ≠ nullSeven := fun hh => hun ((seven_inj x) (hh.trans (seven_self x).symm))
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨hn,seven_same_class hU (hz hx) (hz huz)⟩,by rwa [shift_comm _ x,shift_cancel]⟩
    have hl := Finset.card_le_card hsub
    rwa [seven_size,Finset.card_erase_of_mem hx] at hl
  refine ⟨h,seven_singular hU hu,hne,?_⟩
  calc
    _ = ∑ _x ∈ Z, (Z.card - 1) := by simp
    _ ≤ ∑ x ∈ Z, (B.filter fun y => y ⊕₇ x ∈ Z).card := Finset.sum_le_sum he
    _ = ∑ x ∈ Z, ∑ y ∈ B, if y ⊕₇ x ∈ Z then 1 else 0 := by simp [← Finset.sum_filter]
    _ = ∑ y ∈ B, (partnersSeven Z y).card := by rw [Finset.sum_comm]; simp [partnersSeven]
    _ ≤ ∑ _y ∈ B, (partnersSeven Z h).card := Finset.sum_le_sum hmax
    _ = _ := by rw [Finset.sum_const,hb,smul_eq_mul]

theorem seven_gain (hz : Z ⊆ Y) (hW : spaceSeven W) (hh : h ∈ W) (hn : h ≠ nullSeven) :
    2*(classesSeven W Y).card + (partnersSeven Z h).card ≤ 2*Y.card := by
  have hs : partnersSeven Z h ⊆ Y := (Finset.filter_subset _ _).trans hz
  apply image_gain (translateSeven W) hs
  intro x hx
  refine ⟨h ⊕₇ x,hz (Finset.mem_filter.mp hx).2,?_,seven_coset_eq hW ?_⟩
  · intro he
    apply hn
    apply seven_inj x
    rw [shift_comm x h,he,seven_zero]
  rwa [seven_assoc,seven_self,seven_zero]

theorem seven_minor (hY : familySeven Y) :
    ∃ h, singularSeven h ∧ ∀ W, spaceSeven W → h ∈ W → (classesSeven W Y).card ≤ 4 := by
  by_cases hy : Y.card ≤ 4
  · exact ⟨nullSeven,singular_null,fun W _ _ => Finset.card_image_le.trans hy⟩
  obtain ⟨Z,hz,hc,hsize,hfull⟩ := seven_core hY (by omega)
  obtain ⟨U,hU,z,hu⟩ := seven_enlarge hc (Finset.card_pos.mp (by omega))
  obtain ⟨h,hs,hn,hp⟩ := seven_partners hU hu
  refine ⟨h,hs,?_⟩
  intro W hW hh
  have hg := seven_gain hz hW hh hn
  have hle := seven_size_bound hY.1
  have hl := Finset.card_le_card hz
  have ht : Z.card = 4 ∨ Z.card = 5 ∨ Z.card = 6 ∨ Z.card = 7 ∨ Z.card = 8 := by omega
  have he : 7 ≤ Y.card → Z.card = Y.card := fun he => congrArg Finset.card (hfull he)
  rcases ht with h1|h1|h1|h1|h1 <;> rw [h1] at hp <;> omega

end NearCube
