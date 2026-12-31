-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.Window
public import NearCube.Fixed

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma axis_cluster_bounds (hn : 2 ≤ n) (P : Representatives K r)
    (pl : placed K z r) (hr : 2/3 ≤ r) (hr' : r < 1)
    (ha : legalEnd (1-r) (P.dep i w) (P.dep i (flipAt w i)) A)
    (hm : P.margin i w = 0) (hx : x ∈ cluster K w z r i A) :
    P.dep i w ≤ depth w x i ∧
      P.dep i (flipAt w i) ≤ depth (flipAt w i) x i := by
  have hlim := limited_of_cluster hn pl hr hr' ha.1 ha.2.1 hx
  constructor
  · have hchoice : A < 2 * depth w (P.pts w) i ∨ A ≤ 0.101 := by
      rcases ha.2.2.2 with h | h
      · exact Or.inl h
      · exact Or.inr h.1
    have hmotion := endpoint_motion pl.2.2.1 hr hr' (P.fixed w) hlim
      ha.1 ha.2.1 (hchoice.elim Or.inr Or.inl) (Or.inr hchoice)
    apply le_of_not_gt
    intro hlt
    have hlarge : 2 * P.dep i w ≤ A :=
      (hmotion.2 (sub_neg.mpr hlt)).1
    have hs := (ha.2.2.2.resolve_left (not_lt.mpr hlarge)).2
    unfold Representatives.margin at hm
    have hd : P.dep i w ≤ 0 := by
      simpa [spare, hm] using hs
    have hx0 := (depth_in_cube pl.2.2.1 hlim.1 w i).1
    exact (not_lt_of_ge (hd.trans hx0)) hlt
  · have hr0 : 0 ≤ r := by linarith only [hr]
    have hz := (center_bounds hr0 pl.2.1 pl.2.2.1 w i).2
    have hcell : depth w x i ≤ r + (1-r) * depth w z i := hx.2.1.1
    have hb : depth w z i ≤ 4/3 := by linarith only [hz, hr]
    have hmul := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr'.le)
    have hbound : depth w x i ≤ 3/2 := by
      linarith only [hcell, hmul, hr]
    have hopp : (1/2 : ℝ) ≤ depth (flipAt w i) x i := by
      linarith only [opposite_depth w x i, hbound]
    exact (P.close (flipAt w i) i).1.trans hopp

theorem window_axis (hn : 2 ≤ n) (P : Representatives K r) (pl : placed K z r)
    (hr : 2/3 ≤ r) (hr' : r < 1) (hw : w i = true)
    (h1 : legalEnd (1-r) (P.dep i w) (P.dep i (flipAt w i)) A)
    (h2 : legalEnd (1-r) (P.dep i (flipAt w i)) (P.dep i w) (2*(1-r)-A))
    (hzero : P.margin i w = 0) (x : Euc n) (hx : x ∈ edgeLimits K w z r i A) :
    P.pts (flipAt w i) i ≤ x i ∧ x i ≤ P.pts w i := by
  have hb : P.dep i w ≤ depth w x i ∧
      P.dep i (flipAt w i) ≤ depth (flipAt w i) x i := by
    rcases hx with hx | hx
    · exact axis_cluster_bounds hn P pl hr hr' h1 hzero hx
    · have hlegal : legalEnd (1-r) (P.dep i (flipAt w i))
          (P.dep i (flipAt (flipAt w i) i)) (2*(1-r)-A) := by
        rw [flip_twice]
        exact h2
      have hm : P.margin i (flipAt w i) = 0 := by
        unfold Representatives.margin
        rw [flip_twice, allowance_symm]
        exact hzero
      have h := axis_cluster_bounds hn P pl hr hr' hlegal hm hx
      rw [flip_twice] at h
      exact ⟨h.2, h.1⟩
  have hpos (y : Euc n) : depth w y i = 1 - y i := by
    change 1 - (if w i then (1 : ℝ) else -1) * y i = 1 - y i
    simp [hw]
  have hneg (y : Euc n) : depth (flipAt w i) y i = 1 + y i := by
    linarith only [opposite_depth w y i, hpos y]
  simp only [Representatives.dep, hpos, hneg] at hb
  constructor
  · linarith only [hb.2]
  · linarith only [hb.1]

end NearCube
