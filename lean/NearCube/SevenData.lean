-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PerfectChoice

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {X Y Z U V W T : Finset (Word 7)} {x y z w h : Word 7}

local infixl:65 " ⊕₇ " => wordShift

def nullSeven : Word 7 := fun _ => false
def onesSeven : Word 7 := fun _ => true

def wtSeven (x : Word 7) := hammingDist x nullSeven

def singularSeven (x : Word 7) : Prop := wtSeven x % 4 = 0

def cliqueSeven (X : Finset (Word 7)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, singularSeven (x ⊕₇ y)

def spaceSeven (W : Finset (Word 7)) : Prop :=
  nullSeven ∈ W ∧ cliqueSeven W ∧ W.card = 8

def translateSeven (W : Finset (Word 7)) (x : Word 7) := W.image (wordShift x)

def classesSeven (W X : Finset (Word 7)) := X.image (translateSeven W)

theorem seven_assoc (x y z : Word 7) : x ⊕₇ y ⊕₇ z = x ⊕₇ (y ⊕₇ z) := by
  funext i
  simp [wordShift,Bool.xor_assoc]

@[simp] theorem seven_zero (x : Word 7) : x ⊕₇ nullSeven = x := by
  funext i; simp [wordShift,nullSeven]

@[simp] theorem zero_seven (x : Word 7) : nullSeven ⊕₇ x = x := by
  rw [shift_comm,seven_zero]

@[simp] theorem seven_self (x : Word 7) : x ⊕₇ x = nullSeven := by
  funext i; simp [wordShift,nullSeven]

theorem seven_rotate (x y z : Word 7) : x ⊕₇ (y ⊕₇ z) = y ⊕₇ (x ⊕₇ z) := by
  rw [← seven_assoc,shift_comm x,seven_assoc]

theorem seven_cancel (x y z : Word 7) : (x ⊕₇ y) ⊕₇ (x ⊕₇ z) = y ⊕₇ z := by
  rw [seven_assoc,seven_rotate x y,shift_cancel]

theorem seven_right (x y z : Word 7) : (x ⊕₇ z) ⊕₇ (y ⊕₇ z) = x ⊕₇ y := by
  rw [shift_comm x z,shift_comm y z,seven_cancel]

theorem seven_dist (x y : Word 7) : wtSeven (x ⊕₇ y) = hammingDist x y := by
  unfold wtSeven hammingDist
  congr 1
  ext i
  cases h1 : x i <;> cases h2 : y i <;> simp [wordShift,nullSeven,h1,h2]

theorem seven_iso (x y z : Word 7) : hammingDist (x ⊕₇ y) (x ⊕₇ z) = hammingDist y z := by
  rw [← seven_dist,seven_cancel,seven_dist]

theorem seven_inj (x : Word 7) : Function.Injective (wordShift x) :=
  Function.LeftInverse.injective (shift_cancel x)

@[simp] theorem seven_size (W : Finset (Word 7)) (x : Word 7) :
    (translateSeven W x).card = W.card := Finset.card_image_of_injective _ (seven_inj _)

theorem seven_mem : y ∈ translateSeven W x ↔ x ⊕₇ y ∈ W := by
  constructor
  · intro hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    rwa [shift_cancel]
  exact fun h => Finset.mem_image.mpr ⟨_,h,shift_cancel _ _⟩

theorem seven_clique_shift (hX : cliqueSeven X) (x : Word 7) :
    cliqueSeven (translateSeven X x) := by
  intro u hu v hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
  rw [seven_cancel]
  exact hX y hy z hz

theorem seven_bound (x y : Word 7) : hammingDist x y ≤ 7 := by
  simpa [hammingDist] using Finset.card_le_univ (Finset.univ.filter fun i => x i ≠ y i)

theorem seven_four (hx : singularSeven x) (hn : x ≠ nullSeven) : wtSeven x = 4 := by
  have hb := seven_bound x nullSeven
  have hp : hammingDist x nullSeven ≠ 0 := fun e => hn (eq_of_hammingDist_eq_zero e)
  unfold singularSeven wtSeven at *
  omega

@[simp] theorem singular_null : singularSeven nullSeven := by simp [singularSeven,wtSeven]

theorem seven_four_dist (hs : singularSeven (x ⊕₇ y)) (hne : x ≠ y) :
    hammingDist x y = 4 := by
  rw [← seven_dist]
  apply seven_four hs
  intro h
  exact hne ((seven_inj x) ((seven_self x).trans h.symm))

end NearCube
