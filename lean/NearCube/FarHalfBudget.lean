-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FarHalfGeometry

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

theorem inverse_mass (h : halfBand K) (hi : box z μ ⊆ G '' K) (hp : 0 < μ)
    (i : Fin n) : ∑ j, |inverseRow G μ i j| ≤ 1 := by
  rw [← row_aligned]
  obtain ⟨x,y,hx,hy,he⟩ := sign_preimages h hi hp (alignWord (inverseRow G μ i))
  rw [he]
  have hx' : |x i - 0| ≤ 1 := hx.1 i
  have hy' : |y i - 0| ≤ 1 := hy.1 i
  rw [abs_le] at hx' hy'
  linarith

theorem inverse_excess (h : halfBand K) (hi : box z μ ⊆ G '' K) (hp : 0 < μ)
    (v : Word n) : ∑ i, signExcess (inverseRow G μ i) v ≤ 1 := by
  obtain ⟨x,y,⟨_,a,ha,hx⟩,⟨_,b,hb,hy⟩,he⟩ := sign_preimages h hi hp v
  have bound (i : Fin n) :
      signExcess (inverseRow G μ i) v ≤ (|x i - a i|+|y i - b i|)/2 := by
    unfold signExcess
    rw [he]
    refine max_le (sub_le_iff_le_add.mpr ?_) (by positivity)
    have ha' : |a i - 0| ≤ 1/2 := ha i
    have hb' : |b i - 0| ≤ 1/2 := hb i
    rw [abs_le] at ha' hb' ⊢
    constructor <;> linarith [neg_le_abs (x i - a i),le_abs_self (x i - a i),
      neg_le_abs (y i - b i),le_abs_self (y i - b i)]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)).trans ?_
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  linarith

end NearCube
