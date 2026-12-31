-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Window
public import NearCube.Depth
public import NearCube.SelectReduction
public import NearCube.CrossUpper

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {z x : Euc n} {w : Word n} {i : Fin n} {A r : ℝ}

theorem dep_range (P : Representatives K r) (hout : K ⊆ Q n) (hr : 2/3 ≤ r)
    (hr' : r < 1) (w : Word n) (i : Fin n) :
    0 ≤ P.dep i w ∧ P.dep i w ≤ 1.5*(1-r) := by
  refine ⟨(depth_in_cube hout (P.fixed w).1 w i).1, (P.close w i).2.trans ?_⟩
  rw [div_le_iff₀ (by linarith : 0 < 2+r)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ r - 2/3) (by linarith : 0 ≤ 1-r)]

theorem choose_for_test (P : Representatives K r) (hout : K ⊆ Q n)
    (hr : 2/3 ≤ r) (hr' : r < 1) (ht : P.tested i w) :
    ∃ A, legalEnd (1-r) (P.dep i w) (P.dep i (flipAt w i)) A ∧
      legalEnd (1-r) (P.dep i (flipAt w i)) (P.dep i w) (2*(1-r)-A) := by
  have hp := dep_range P hout hr hr' w i
  have hm := dep_range P hout hr hr' (flipAt w i) i
  exact select_reduction (by linarith) (by linarith) hp.1 hm.1 hp.2 hm.2 ht.2

theorem strip_depth (hn : 2 ≤ n) (P : Representatives K r)
    (pl : placed K z r) (hr : 2/3 ≤ r) (hr' : r < 1)
    (h1 : legalEnd (1-r) (P.dep i w) (P.dep i (flipAt w i)) A)
    (h2 : legalEnd (1-r) (P.dep i (flipAt w i)) (P.dep i w) (2*(1-r)-A))
    (x : Euc n) (hx : x ∈ edgeLimits K w z r i A) :
    x ∈ frontier K ∧ ∀ l, l ≠ i → depth w x l ≤ 0.52 := by
  rcases hx with h|h
  · exact ⟨h.1, outer_depth hn P pl hr hr' h1 h⟩
  · refine ⟨h.1, fun l hl => ?_⟩
    rw [← equal_depth hl]
    exact outer_depth hn P pl hr hr' (by rw [flip_twice]; exact h2) h l hl

theorem selected_cross_upper (P : Representatives K r) (W : Window P i w)
    (ht : P.total i w ≤ 2*(1-r)) {f : Coords n} (hf : f i = 1) (hn : offNorm i f ≤ 0.41) :
    W.combo.cost ≤ form f (P.pts w) - form f (P.pts (flipAt w i)) +
        1.5*P.margin i w + 0.26*W.combo.residue f := by
  obtain ⟨a,d,h,he⟩ := W.projected ht f hf hn
  exact (cross_upper W.combo hf h W.near).trans (add_le_add_left he _)

end NearCube
