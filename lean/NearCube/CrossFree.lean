-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalLight

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

theorem cross_free (hK : IsConvexBody K) (ho : K ⊆ Q n) (hl : crossLights K)
    (hx : x ∈ frontier K) (hn : orthant (flipAt w i) x)
    (hout : ∀ j, j ≠ i → depth (flipAt w i) x j ≤ 0.406) :
    Illuminates K (otherEndLight w i 0.169) x := by
  apply hl w x hx _ 1.094 (by norm_num)
  have hxi : -1 ≤ reflectAt w x i := (abs_le.mp
    (reflected_bound w (ho (hK.frontier_subset hx)) i)).1
  have hxi' : reflectAt w x i ≤ 0 := by
    have hi := hn i
    have he : reflectAt (flipAt w i) x i = - reflectAt w x i := by
      unfold reflectAt signedVertex flipAt
      cases hw : w i <;> simp [hw]
    linarith
  rw [overflow,Finset.sum_eq_single i]
  · rw [max_lt_iff, sub_lt_iff_lt_add]
    simp only [singleTest,eq_self,ite_true,abs_lt]
    constructor
    · constructor <;> linarith
    · norm_num
  · intro j _ hj
    have he : reflectAt (flipAt w i) x j = reflectAt w x j := by
      simp [reflectAt,signedVertex,flipAt,hj]
    have hu := (abs_le.mp (reflected_bound w (ho (hK.frontier_subset hx)) j)).2
    have hd := hout j hj
    unfold depth at hd
    apply max_eq_right
    simp only [singleTest, ite_eq_right hj, sub_nonpos, abs_le]
    constructor <;> linarith
  · simp

theorem cross_designated (hK : IsConvexBody K) (ho : K ⊆ Q n) (hl : crossLights K)
    (hx : x ∈ frontier K) (hn : orthant w x)
    (hf : ¬ Illuminates K (otherEndLight w i 0.169) x) :
    depth w x i ≤ 0.2685 := by
  by_contra! hbad
  apply hf
  apply hl w x hx _ (1/2) (by norm_num)
  rw [overflow,Finset.sum_eq_single i]
  · rw [max_lt_iff, sub_lt_iff_lt_add]
    simp only [singleTest,eq_self,ite_true,abs_lt]
    unfold depth at hbad
    have hi := hn i
    constructor
    · constructor <;> linarith
    · norm_num
  · intro j _ hj
    have hu := (abs_le.mp (reflected_bound w (ho (hK.frontier_subset hx)) j)).2
    have hd := hn j
    apply max_eq_right
    simp only [singleTest, ite_eq_right hj, sub_nonpos, abs_le]
    constructor <;> linarith
  · simp

end NearCube
