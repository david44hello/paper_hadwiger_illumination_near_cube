-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Enclosure

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

abbrev Four := Fin 4
abbrev SlabSigns (n : ℕ) := Four → Fin n → ℝ

def weightCount (w : Coords n) (p : ℝ) : ℕ :=
  (Finset.univ.filter fun A : Finset (Fin n) => ∑ i ∈ A, w i < p).card

def lightWeights (w : Coords n) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, w i ≤ 1/4000)

def balancedSlabs (w : Coords n) (S : SlabSigns n) : Prop :=
  (∀ a i, |S a i| = 1) ∧ ∀ a b, a ≠ b →
    |∑ i, w i * S a i * S b i| ≤ 0.01

def slabRow (w : Coords n) (S : SlabSigns n) (a : Four) : Coords n :=
  fun i => w i * S a i

def slabs (w : Coords n) (S : SlabSigns n) (b : ℝ) : Set (Euc n) :=
  {x ∈ Q n | ∀ a, |form (slabRow w S a) x| ≤ b}

def mass4 (p : Four → ℝ) : ℝ := ∑ a, |p a|

def spread (p : Four → ℝ) (y : ℝ) : Prop :=
  0 ≤ y ∧ (∀ a, |p a| ≤ mass4 p / 4 + 0.75*y) ∧
    ∀ a b, |p a| - |p b| ≤ y

/-- Modify two entries of a sign column, with zero net change of the weights. -/
def adjustment (δ : Four → ℝ) : Prop :=
  ∃ a b : Four, ∀ l, δ l =
    (if l = a then (1:ℝ) else 0) - (if l = b then (1:ℝ) else 0)

def testColumn (S : SlabSigns n) (D : Fin n → Four → ℝ) (i : Fin n) (a : Four) : ℝ :=
  (1 + 0.445 * D i a) * S a i

def testVector (S : SlabSigns n) (D : Fin n → Four → ℝ) (p : Four → ℝ) : Euc n :=
  WithLp.toLp 2 fun i => ∑ a, p a * testColumn S D i a

def slabStep (S : SlabSigns n) (D : Fin n → Four → ℝ) (p : Four → ℝ) (i : Fin n)
    (y e : ℝ) : Euc n :=
  testVector S D p + (1.51*y*e) • EuclideanSpace.single i 1

theorem weight_count_attained (hn : 0 < n) (p : ℝ) :
    ∃ w : Coords n, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ weightCount w p = capCount n p := by
  let w : Coords n := fun _ => (n:ℝ)⁻¹
  have hw : ∑ i, w i = 1 := by
    have hn' : (n:ℝ) ≠ 0 := by positivity
    simp [w,hn']
  let C := {k : ℕ | ∃ v : Coords n, (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧ weightCount v p = k}
  have hC : C.Nonempty := ⟨weightCount w p,w,fun _ => by unfold w; positivity,hw,rfl⟩
  exact Nat.sInf_mem hC

end NearCube
