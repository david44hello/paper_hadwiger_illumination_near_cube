-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SevenChoose

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {X Y Z U V W T : Finset (Word 7)} {x y z w h : Word 7}

local infixl:65 " ⊕₇ " => wordShift

theorem seven_classes_size (hW : spaceSeven W) (X : Finset (Word 7)) :
    ((classesSeven W X).biUnion id).card ≤ (classesSeven W X).card * 8 := by
  have he (A) (h : A ∈ classesSeven W X) : (id A).card = 8 := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact (seven_size W x).trans hW.2.2
  apply Finset.card_biUnion_le.trans
  rw [Finset.sum_congr rfl he,Finset.sum_const,smul_eq_mul]

theorem seven_misses (hb : w ∉ (classesSeven W X).biUnion id) :
    Disjoint (translateSeven W w) X := by
  rw [Finset.disjoint_left]
  intro x hx h
  apply hb
  refine Finset.mem_biUnion.mpr ⟨translateSeven W x,Finset.mem_image_of_mem _ h,?_⟩
  apply seven_mem.mpr
  rw [shift_comm]
  exact seven_mem.mp hx

theorem seven_avoid (hX : familySeven X) (hY : familySeven Y) :
    ∃ W, spaceSeven W ∧ ∃ b, oddWord b = false ∧ Disjoint (translateSeven W b) (X ∪ Y) := by
  obtain ⟨W,hW,hc⟩ := seven_choose hX hY
  let A := (classesSeven W X).biUnion id
  let B := (classesSeven W Y).biUnion id
  have ha : A.card ≤ (classesSeven W X).card * 8 := seven_classes_size hW X
  have hb : B.card ≤ (classesSeven W Y).card * 8 := seven_classes_size hW Y
  have hn : ¬ colorClass 7 false ⊆ A ∪ B := by
    intro h
    have hl := (Finset.card_le_card h).trans (Finset.card_union_le A B)
    rw [color_card (by decide)] at hl
    omega
  obtain ⟨b,hb',hn⟩ := Finset.not_subset.mp hn
  have h1 : b ∉ A := fun h => hn (Finset.mem_union_left _ h)
  have h2 : b ∉ B := fun h => hn (Finset.mem_union_right _ h)
  exact ⟨W,hW,b,in_color.mp hb',Finset.disjoint_union_right.mpr
    ⟨seven_misses h1,seven_misses h2⟩⟩

theorem seven_reverse (x : Word 7) : oddWord (onesSeven ⊕₇ x) = !oddWord x := by
  have hh := seven_complement x x
  rw [hammingDist_self,add_zero] at hh
  have hn : oddWord (onesSeven ⊕₇ x) ≠ oddWord x := by
    rw [Ne,seven_parity,hh]
    decide
  cases h1 : oddWord (onesSeven ⊕₇ x) <;> cases h2 : oddWord x <;> simp [h1,h2] at hn ⊢

theorem seven_flip_family (hX : familySeven X) (x : Word 7) :
    familySeven (translateSeven X x) := by
  constructor
  · intro v hv u hu hne
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    rw [seven_iso]
    exact hX.1 y hy z hz (fun h => hne (congrArg _ h))
  intro v hv u hu
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
  rw [seven_iso]
  exact hX.2 y hy z hz

end NearCube
