-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeMiss
public import NearCube.ClusterLimit
public import NearCube.FreeEnd

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {z x : Euc n} {w : Word n} {i : Fin n} {A r ε : ℝ}

/-- Make the free direction serve the opposite endpoint. At the limit
the designated end inherits a test for the edge coordinate itself. -/
theorem designated (pl : placed K z r) (hr : 2/3 ≤ r) (hr' : r < 1)
    (heq : illuminationNumber K = 2^n) (w : Word n) (i : Fin n) :
    ∃ x ∈ cluster K w z r i 0, ¬ Illuminates K (inward w (edgeTest w z r i i 0)) x := by
  rw [← no_perturbation w z r i i 0]
  apply cluster_sequence (continuousAt_inward_perturbed w z r i i 0) hr hr' pl.1
  intro ε hp
  have ha : (0:ℝ) ≤ 2*(1-r) := by linarith
  obtain ⟨x,hx,hmiss,hc,h1,h2⟩ := endpoint_miss pl hp le_rfl ha heq w i
    (inward w (perturbed w z r i i 0 ε))
  refine ⟨x,hx,hmiss,?_,h1,h2⟩
  rcases hc with h | h
  · exact h
  exact (hmiss (serve_opposite hp pl.2.1 pl.2.2.1 hx (pl.1.frontier_subset hx)
    (center_bounds (by linarith only [hr]) pl.2.1 pl.2.2.1 _) h)).elim

theorem edge_test_nonzero (hn : 2 ≤ n) (pl : placed K z r)
    (hr : 2/3 ≤ r) (ha : A < 2*(1-r)) (w : Word n) (i j : Fin n) :
    inward w (edgeTest w z r i j A) ≠ 0 := by
  have hcard : 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  haveI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨l,hl⟩ := exists_ne j
  have hb := (center_bounds (by linarith only [hr]) pl.2.1 pl.2.2.1 w l).1
  have ht : 0 < edgeTest w z r i j A l := by
    simp only [edgeTest, ite_eq_right_iff, hl, ite_false]
    split <;> linarith
  have hs : signedVertex w l ≠ 0 := by
    change (if w l then (1:ℝ) else -1) ≠ 0
    split <;> norm_num
  intro h
  have he := congrArg (fun u : Euc n => u l) h
  exact neg_ne_zero.mpr (mul_ne_zero hs ht.ne') he

end NearCube
