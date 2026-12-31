-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem pair_blocks {δ v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) (hd : δ < 0.001)
    (hr : 2/3 ≤ r) (pl : placed K z r) (hc : x ∈ cluster K w z r i A)
    (hy : y ∈ K) (hji : j ≠ i)
    (ho : ∀ l, l ≠ i →
      |(1-v)*depth w y l + v*depth w z l - depth w x l -
        v*(1-δ)*(if l = j then depth w z l - (2-r) else depth w z l)| < v*r)
    (step : ∀ (q : Word n) (m : Coords n),
      (∀ l, |(1-v)*depth q y l + v*depth q z l-depth q x l-v*(1-δ)*m l| < v*r) →
        Illuminates K (inward q m) x) :
    let b := depth w z i
    let d := depth w x i
    let c := depth w y i
    v*r ≤ |(1-v)*c + v*b - d - v*(1-δ)*(b-A)| ∧
      v*r ≤ |(1-v)*(2-c) + v*(2-b) - (2-d) -
      v*(1-δ)*((2-b)-(2*(1-r)-A))| := by
  dsimp only
  have he (q : Word n) (B : ℝ) :
      edgeTest q z r i j B i = depth q z i - B := by
    unfold edgeTest
    rw [if_neg hji.symm, if_pos (Eq.refl i)]
  constructor
  · apply le_of_not_gt
    intro hi
    have hm := hc.2.2.1 j hji
    rw [no_perturbation] at hm
    apply hm
    apply step
    intro l
    by_cases hl : l = i
    · subst l
      rw [he]
      exact hi
    · simpa only [edgeTest, if_neg hl, sub_zero] using ho l hl
  · apply le_of_not_gt
    intro hi
    have hm := hc.2.2.2 j hji
    rw [no_perturbation] at hm
    apply hm
    apply step
    intro l
    by_cases hl : l = i
    · subst l
      have hop (u : Euc n) :
          depth (flipAt w i) u i = 2 - depth w u i := by
        linarith only [opposite_depth w u i]
      rw [he, hop y, hop z, hop x]
      exact hi
    · simpa only [edgeTest, if_neg hl, sub_zero, equal_depth hl] using ho l hl

end NearCube
