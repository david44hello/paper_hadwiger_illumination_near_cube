-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeSmall
public import NearCube.FlatPrescribe
public import NearCube.FlatGeneral

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

def doubleSet (i : Fin n) (X : Finset (Word n)) :=
  X ∪ X.image (bitFlip i)

theorem flip_center_card (c : Word n) : (flipSet c).card = n := by
  rw [flipSet,Finset.card_image_of_injective _ (flip_bit_inj c),Finset.card_univ,Fintype.card_fin]

theorem flip_center_sep (c : Word n) : separated 2 (flipSet c) := by
  have h (w) (hw : w ∈ flipSet c) : oddWord w = !oddWord c := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact odd_flip _ _
  exact fun v hv w hw => color_separated (!oddWord c) v (in_color.mpr (h v hv)) w
    (in_color.mpr (h w hw))

theorem double_size (hs : separated 2 X) (i : Fin n) :
    (doubleSet i X).card = 2*X.card := by
  have hd : Disjoint X (X.image (bitFlip i)) := by
    refine Finset.disjoint_left.mpr fun v hv h => ?_
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    exact independent_flip hs hw i hv
  rw [doubleSet,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (bitFlip i).injective,two_mul]

theorem double_closed (hv : v ∈ doubleSet i X) : flipAt v i ∈ doubleSet i X := by
  rcases Finset.mem_union.mp hv with h|h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem (bitFlip i) h)
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_union_left _ (show flipAt (flipAt w i) i ∈ X by rwa [flip_twice])

theorem double_limit (hx : separated 2 X) (hA : A ⊆ doubleSet i X) (ha : separated 2 A) :
    A.card ≤ X.card ∧ (X.card ≤ A.card → doubleSet i A = doubleSet i X) := by
  have hs : doubleSet i A ⊆ doubleSet i X := by
    intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · exact hA h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    exact double_closed (hA hw)
  have hh := Finset.card_le_card hs
  rw [double_size ha,double_size hx] at hh
  refine ⟨by omega, fun h => Finset.eq_of_subset_of_card_le hs ?_⟩
  rw [double_size ha,double_size hx]
  omega

theorem double_flip_set (c : Word n) (i : Fin n) :
    doubleSet i (flipSet c) = flipSet c ∪ flipSet (flipAt c i) := by
  unfold doubleSet
  congr 1
  rw [flipSet,flipSet,Finset.image_image]
  apply Finset.image_congr
  intro j _
  change flipAt (flipAt c j) i = _
  by_cases h : i = j
  · rw [h]
  exact flips_commute c (Ne.symm h)

end NearCube
