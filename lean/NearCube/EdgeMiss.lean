-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeCounting
public import NearCube.NeighborCell
public import NearCube.PlainCells
public import NearCube.CenterBounds

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {z x : Euc n} {w : Word n} {i : Fin n} {A r ε : ℝ}

theorem complement_trim (hp : smallPerturb r ε) (A : ℝ) :
    trim r A ε + trim r (2*(1-r)-A) ε = 2*(1-r)-ε := by
  unfold trim
  rw [← mul_add, add_sub_cancel]
  have h : 2*(1-r) ≠ 0 := by linarith only [hp.2.1]
  rw [sub_mul, one_mul, div_mul_cancel₀ _ h]

theorem must_be_endpoint (pl : placed K z r) (hp : smallPerturb r ε)
    (ha : 0 ≤ A) (ha' : A ≤ 2*(1-r)) (hx : x ∈ frontier K)
    (ht : depth w x i ≤ r+(1-r)*depth w z i)
    (h1 : missesAt K w z r i A ε x)
    (h2 : missesAt K (flipAt w i) z r i (2*(1-r)-A) ε x)
    (hp1 : missesPlain K w z r i ε x) :
    endpointCell w z r i ε x := by
  obtain ⟨hk,hi,ho,_⟩ := pl
  have hb := center_bounds (by linarith only [hp.1] : 0 ≤ r) hi ho
  have hxK := hk.frontier_subset hx
  refine ⟨ht,?_⟩
  rcases ordinary_cell hp hi ho hx hxK (hb w) ht hp1 with h | ⟨j,hji,hj,he⟩
  · exact h
  have hplus := neighbor_cell hp hi ho hx hxK (hb w) ha ha' hji hj he h1
  have hminus := neighbor_cell hp hi ho hx hxK (hb (flipAt w i))
    (sub_nonneg.mpr ha') (sub_le_self _ ha) hji
    (by rw [equal_depth hji]; exact hj)
    (fun l hl hl' => by rw [equal_depth hl]; exact he l hl hl') h2
  have hgap : (1-ε)*(2-(2*(1-r)-ε)) < 2*r := by
    nlinarith only [hp.1,hp.2.2.1,mul_pos hp.2.2.1 (by linarith only [hp.1] : 0 < 2*r-1), sq_nonneg ε]
  exfalso
  rw [← complement_trim hp A] at hgap
  have hscale := congrArg (fun a : ℝ => (1-ε)*a) (opposite_depth w z i)
  change (1-ε)*(depth w z i + depth (flipAt w i) z i) = (1-ε)*2 at hscale
  linarith only [hplus,hminus,hgap,hscale,opposite_depth w x i,opposite_depth w z i]

theorem endpoint_miss (pl : placed K z r) (hp : smallPerturb r ε)
    (ha : 0 ≤ A) (ha' : A ≤ 2*(1-r)) (heq : illuminationNumber K = 2^n)
    (w : Word n) (i : Fin n) (v : Euc n) :
    ∃ x ∈ frontier K, ¬ Illuminates K v x ∧
      (endpointCell w z r i ε x ∨ endpointCell (flipAt w i) z r i ε x) ∧
      missesAt K w z r i A ε x ∧ missesAt K (flipAt w i) z r i (2*(1-r)-A) ε x := by
  obtain ⟨x,hx,hv,h1,h2,g1,g2⟩ := edge_miss heq w z r i A ε v
  refine ⟨x,hx,hv,?_,h1,h2⟩
  by_cases hg : depth w x i ≤ r+(1-r)*depth w z i
  · exact Or.inl (must_be_endpoint pl hp ha ha' hx hg h1 h2 g1)
  right
  have hg' : depth (flipAt w i) x i ≤ r+(1-r)*depth (flipAt w i) z i := by
    linarith only [hg,opposite_depth w x i,
      congrArg (fun a : ℝ => (1-r)*a) (opposite_depth w z i)]
  refine must_be_endpoint pl hp (sub_nonneg.mpr ha') (sub_le_self _ ha) hx hg' h2 ?_ g2
  rw [flip_twice, sub_sub_cancel]
  exact h1

end NearCube
