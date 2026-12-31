-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialData
public import NearCube.EdgeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

abbrev Five := Fin 5

def nearTest (x y : ℝ) : ℕ := if 5*(x+y) < 2 then 1 else 0

def mixedTest (x y : ℝ) : ℕ := if 8*x+5*y < 2 then 1 else 0

def shiftScore (f : Coords 5) : ℕ :=
  ∑ i, ∑ j, if i = j then 0 else nearTest (f i) (f j) + 2 * mixedTest (f i) (f j)

def shiftServed (D : Word 5 → Coords 5) (v : Word 5) (i j : Five) : ℕ :=
  nearTest (D v i) (D v j) +
    mixedTest (D (flipAt v i) i) (D (flipAt v i) j) +
    mixedTest (D (flipAt v j) j) (D (flipAt v j) i)

def fiveWeights (f : Coords 5) : Prop :=
  (∀ i, 0 < f i) ∧ (∑ i, f i) = 1 ∧ (∀ i j, i ≠ j → f i + f j < 1/2)

/-- Each of the three mixed tests on the first coordinate is served.
The three failures at the other end identify both extreme indices. -/
def shiftPattern (f : Coords 5) (a e : Five) : Prop :=
  a ≠ e ∧ 1/3 ≤ f a + f e ∧
  (∀ j, j ≠ a → j ≠ e → mixedTest (f a) (f j) = 1) ∧
  (∀ i j, i ≠ j → (∀ b, b ≠ i → b ≠ j → nearTest (f i) (f b) = 0) →
    i = e ∧ j = a)

def nearTen (a b c d e : ℝ) : ℕ :=
  nearTest a b + nearTest a c + nearTest a d + nearTest a e +
  nearTest b c + nearTest b d + nearTest b e + nearTest c d + nearTest c e + nearTest d e

def mixFive (a b c d e : ℝ) : ℕ :=
  mixedTest a b + mixedTest a c + mixedTest a d + mixedTest a e + mixedTest b a

def sortedFive (a b c d e : ℝ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧ d + e < 1/2 ∧ a+b+c+d+e = 1

def equalityFive (a b c d e : ℝ) : Prop :=
  1/3 ≤ a+e ∧ mixedTest a b = 1 ∧ mixedTest a c = 1 ∧ mixedTest a d = 1 ∧
  nearTest a b = 1 ∧ nearTest a c = 1 ∧ nearTest a d = 1 ∧ nearTest a e = 1 ∧
  nearTest b c = 1 ∧ nearTest b d = 1

theorem near_symm (x y : ℝ) : nearTest x y = nearTest y x := by
  simp only [nearTest,add_comm x y]

end NearCube
