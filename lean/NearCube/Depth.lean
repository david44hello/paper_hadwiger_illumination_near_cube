-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Fixed
public import NearCube.DepthInside
public import NearCube.DepthOutside
public import NearCube.DepthPair
public import NearCube.DepthNumeric
public import NearCube.MixedBox

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {z x : Euc n} {w : Word n} {i j : Fin n} {A r : ℝ}

theorem large_outside (pl : placed K z r) (hr : 2/3 ≤ r) (hr' : r < 1)
    (ha : 0 ≤ A) (ha' : A ≤ 2*(1-r)) (hc : x ∈ cluster K w z r i A)
    (hji : j ≠ i) (hlarge : 0.52 < depth w x j) (hjr : depth w x j ≤ r)
    (hmax : ∀ l, l ≠ i → depth w x l ≤ depth w x j) :
    depth w x i ≤ 2-0.78*(2+r-A) := by
  obtain ⟨y,hy,he⟩ := depth_at_facet pl.2.2.2 w j
  have ho := pl.2.2.1
  have hb := center_bounds (by linarith : 0 ≤ r) pl.2.1 ho w
  have dx := depth_in_cube ho (pl.1.frontier_subset hc.1) w
  have dy := depth_in_cube ho hy w
  by_contra! h
  let δ := min (0.0005 : ℝ) ((depth w x i - (2-0.78*(2+r-A))) / 4)
  have hd : 0 < δ := lt_min (by norm_num) (by linarith)
  have hd' : δ < 0.001 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let v := max (0.78 : ℝ) ((depth w x j-0.2*δ)/r)
  have aux (l : Fin n) (hl : l ≠ i) := outside_estimate hr hr' hlarge hjr hd hd'
    (rfl : v = _) (hb l).1 (hb l).2 (dx l).1 (hmax l hl) (dy l).1 (dy l).2
  have hv : 0.78 ≤ v := (aux j hji).1
  have hv' := (aux j hji).2.1
  have hv0 : 0 < v := by linarith
  have hs := pair_blocks hv0 hv' hd' hr pl hc hy hji (by
    intro l hl
    by_cases hlj : l = j
    · subst l
      rw [if_pos rfl, he, mul_zero, zero_add]
      exact (aux j hji).2.2.2
    · rw [if_neg hlj]
      exact (aux l hl).2.2.1)
    (fun q m => mixed_box pl hr hc.1 hy hv0 hv' (mul_pos hv0 (by linarith)) m)
  have ht := inside_estimate hr hr' hd hd' hv hv' (hb i).1 (hb i).2 ha ha'
    hc.2.1.1 (dy i).1 (dy i).2 hs.1 hs.2
  have hδ : δ ≤ (depth w x i - (2-0.78*(2+r-A))) / 4 := min_le_right _ _
  linarith only [ht,hδ,h]

theorem outer_depth (hn : 2 ≤ n) (P : Representatives K r)
    (pl : placed K z r) (hr : 2/3 ≤ r) (hr' : r < 1)
    (legal : legalEnd (1-r) (P.dep i w) (P.dep i (flipAt w i)) A)
    (hc : x ∈ cluster K w z r i A) :
    ∀ l, l ≠ i → depth w x l ≤ 0.52 := by
  intro l hl
  let O := Finset.univ.erase i
  have hlO : l ∈ O := Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩
  obtain ⟨j,hj,hjmax⟩ := Finset.exists_max_image O (depth w x) ⟨l,hlO⟩
  have hji := (Finset.mem_erase.mp hj).1
  apply le_trans (hjmax l hlO)
  by_contra! hlarge
  have H := limited_of_cluster hn pl hr hr' legal.1 legal.2.1 hc
  have hd := large_outside pl hr hr' legal.1 legal.2.1.le hc hji hlarge
    (H.2.1 j hji).le (fun k hk => hjmax k (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩))
  have hchoice : A ≤ 0.101 ∨ A < 2*depth w (P.pts w) i :=
    legal.2.2.2.elim Or.inr (fun h => Or.inl h.1)
  have hmot := endpoint_motion pl.2.2.1 hr hr' (P.fixed w) H legal.1 legal.2.1 hchoice
    (Or.inr hchoice.symm)
  have hpos := depth_in_cube pl.2.2.1 (P.fixed w).1 w
  have hdx := (depth_in_cube pl.2.2.1 H.1 w i).1
  apply hlarge.not_ge
  apply depth_numeric (H := depth w x i - depth w (P.pts w) i) hr hr'
    (hpos i).1 (P.close w i).1 (hpos j).1 (P.close w j).1 legal.1 legal.2.1 hchoice
    (by linarith) (by linarith)
  · intro h
    linarith only [(abs_le.mp (hmot.1 h j hji)).2]
  · exact fun h => (hmot.2 h).2.1

end NearCube
