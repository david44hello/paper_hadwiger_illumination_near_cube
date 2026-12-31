-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SevenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {X Y Z U V W T : Finset (Word 7)} {x y z w h : Word 7}

local infixl:65 " ⊕₇ " => wordShift

def bitValue (x : Word 7) (i : Fin 7) : ℕ := if x i then 1 else 0

theorem seven_weight (x : Word 7) : wtSeven x = ∑ i, bitValue x i := by
  simp [bitValue,wtSeven,hammingDist,nullSeven,← Finset.sum_filter]

theorem seven_double (x y : Word 7) :
    wtSeven (x ⊕₇ y) + 2 * (∑ i, bitValue x i * bitValue y i) = wtSeven x + wtSeven y := by
  simp only [seven_weight,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h1 : x i <;> cases h2 : y i <;> simp [bitValue,wordShift,h1,h2]

theorem seven_triple (x y z : Word 7) :
    wtSeven (x ⊕₇ y ⊕₇ z) + wtSeven x + wtSeven y + wtSeven z =
      wtSeven (x ⊕₇ y) + wtSeven (x ⊕₇ z) + wtSeven (y ⊕₇ z) +
        4 * (∑ i, bitValue x i * bitValue y i * bitValue z i) := by
  simp only [seven_weight,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h1 : x i <;> cases h2 : y i <;> cases h3 : z i <;>
    simp [bitValue,wordShift,h1,h2,h3]

theorem seven_quadratic (hx : singularSeven x) (hy : singularSeven y) (hz : singularSeven z)
    (hxy : singularSeven (x ⊕₇ y))
    (he : singularSeven (x ⊕₇ z) ↔ singularSeven (y ⊕₇ z)) :
    singularSeven (x ⊕₇ y ⊕₇ z) := by
  have ht := seven_triple x y z
  have h1 := seven_double x z
  have h2 := seven_double y z
  unfold singularSeven at *
  omega

theorem seven_complement (x y : Word 7) :
    hammingDist (onesSeven ⊕₇ x) y + hammingDist x y = 7 := by
  rw [← seven_dist,← seven_dist x y,seven_assoc,seven_weight,seven_weight,
    ← Finset.sum_add_distrib]
  have he (u : Word 7) (i : Fin 7) : bitValue (onesSeven ⊕₇ u) i + bitValue u i = 1 := by
    cases h : u i <;> simp [bitValue,wordShift,onesSeven,h]
  simp [he]

theorem seven_parity (x y : Word 7) :
    (oddWord x = oddWord y ↔ hammingDist x y % 2 = 0) := by
  suffices hh : ∀ n : ℕ, ∀ x : Word 7, hammingDist x y = n →
      (oddWord x = oddWord y ↔ n % 2 = 0) from hh _ _ rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    rw [eq_of_hammingDist_eq_zero hu]; simp
  | succ n ih =>
    intro u hu
    have hn : u ≠ y := by rintro rfl; simp at hu
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have he := hamming_erase hi
    have hh := ih (flipAt u i) (by omega)
    rw [odd_flip] at hh
    cases h1 : oddWord u <;> cases h2 : oddWord y <;> simp [h1,h2] at hh ⊢ <;> omega

end NearCube
