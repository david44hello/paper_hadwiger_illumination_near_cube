-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SevenPlotkin
public import NearCube.SevenQuadratic

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {X Y Z U V W T : Finset (Word 7)} {x y z w h : Word 7}

local infixl:65 " ⊕₇ " => wordShift

def familySeven (X : Finset (Word 7)) : Prop :=
  separated 4 X ∧ ∀ x ∈ X, ∀ y ∈ X, hammingDist x y % 2 = 0

theorem family_of_neighbor (ht : oneNeighbor T) (c : Bool) : familySeven (byParity T c) := by
  have he (x) (hx : x ∈ byParity T c) (y) (hy : y ∈ byParity T c) :
      hammingDist x y % 2 = 0 :=
    (seven_parity x y).mp ((in_parity.mp hx).2.trans (in_parity.mp hy).2.symm)
  refine ⟨?_,he⟩
  intro x hx y hy hne
  have hp := he x hx y hy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hh := hamming_erase hi
  have hu : flipAt x i ≠ y := by
    intro hu
    rw [hu,hammingDist_self] at hh
    omega
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  have hk := hamming_erase hj
  by_contra! h
  have he' : flipAt (flipAt x i) j = y := eq_of_hammingDist_eq_zero (by omega)
  have hi' := ht (flipAt x i) j i (by rw [he']; exact (in_parity.mp hy).1)
    (by rw [flip_twice]; exact (in_parity.mp hx).1)
  rw [hi',flip_twice] at he'
  contradiction

theorem family_of_clique (hc : cliqueSeven X) : familySeven X := by
  refine ⟨fun x hx y hy hn => (seven_four_dist (hc _ hx _ hy) hn).ge,?_⟩
  intro x hx y hy
  by_cases h : x = y
  · simp [h]
  rw [seven_four_dist (hc _ hx _ hy) h]

theorem seven_near (hX : familySeven X) (hx : x ∈ X) (hy : y ∈ X)
    (h : hammingDist x y < 6) : singularSeven (x ⊕₇ y) := by
  by_cases hn : x = y
  · simp [hn]
  have hf := hX.2 x hx y hy
  have hd := hX.1 x hx y hy hn
  rw [singularSeven,seven_dist]; omega

theorem seven_far_unique (hX : familySeven X) (hy : y ∈ X) (hz : z ∈ X)
    (h1 : 6 ≤ hammingDist x y) (h2 : 6 ≤ hammingDist x z) : y = z := by
  by_contra hn
  have h3 := hX.1 y hy z hz hn
  have h4 := seven_complement x y
  have h5 := seven_complement x z
  have h6 := hammingDist_triangle y (onesSeven ⊕₇ x) z
  rw [hammingDist_comm y (onesSeven ⊕₇ x)] at h6
  omega

theorem seven_far_row (hx : x ∈ X) (hy : y ∈ X) (h : 6 ≤ hammingDist x y) :
    x ∈ farSeven X ∧ y ∈ farSeven X ∧ x ≠ y := by
  exact ⟨Finset.mem_filter.mpr ⟨hx,y,hy,h⟩,
    Finset.mem_filter.mpr ⟨hy,x,hx,by rwa [hammingDist_comm]⟩,
    by rintro rfl; simp at h⟩

theorem seven_far_bound (hX : familySeven X) (hx : 5 ≤ X.card) :
    (farSeven X).card ≤ 3 ∧ (7 ≤ X.card → (farSeven X).card = 0) := by
  have h := seven_budget hX.1
  have hl := seven_size_bound hX.1
  have hh : X.card = 5 ∨ X.card = 6 ∨ X.card = 7 ∨ X.card = 8 := by omega
  rcases hh with he|he|he|he <;> rw [he] at h ⊢ <;> omega

theorem seven_core (hX : familySeven X) (hx : 5 ≤ X.card) :
    ∃ Z ⊆ X, cliqueSeven Z ∧ X.card ≤ Z.card + 1 ∧ (7 ≤ X.card → Z = X) := by
  obtain ⟨hb,hz⟩ := seven_far_bound hX hx
  by_cases h : ∃ x ∈ X, ∃ y ∈ X, 6 ≤ hammingDist x y
  case neg =>
    push Not at h
    exact ⟨X,Finset.Subset.refl _,fun x hx y hy => seven_near hX hx hy (h _ hx _ hy),
      by omega,fun _ => rfl⟩
  obtain ⟨x,hx',y,hy,hxy⟩ := h
  obtain ⟨h1,h2,hne⟩ := seven_far_row hx' hy hxy
  have hlt : X.card < 7 := by
    have := Finset.card_pos.mpr (show (farSeven X).Nonempty from ⟨_,h1⟩)
    omega
  refine ⟨X.erase x,Finset.erase_subset _ _,?_,by rw [Finset.card_erase_of_mem hx']; omega,
    fun he => (hlt.not_ge he).elim⟩
  intro u hu v hv
  obtain ⟨hux,hu⟩ := Finset.mem_erase.mp hu
  obtain ⟨hvx,hv⟩ := Finset.mem_erase.mp hv
  apply seven_near hX hu hv
  by_contra! hd
  obtain ⟨h3,h4,huv⟩ := seven_far_row hu hv hd
  have huy : u ≠ y := by
    rintro rfl
    exact hvx (seven_far_unique hX hv hx' hd (by rwa [hammingDist_comm]))
  have hvy : v ≠ y := by
    rintro rfl
    exact hux (seven_far_unique hX hu hx' (by rwa [hammingDist_comm]) (by rwa [hammingDist_comm]))
  have hs : ({u,v,x,y} : Finset (Word 7)) ⊆ farSeven X := by
    exact Finset.insert_subset h3 (Finset.insert_subset h4
      (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2)))
  have hl := Finset.card_le_card hs
  simp [hux,hvx,huy,hvy,huv,hne] at hl
  omega

end NearCube
