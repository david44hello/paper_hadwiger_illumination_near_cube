-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ChosenEnd
public import NearCube.BarrierAlgebra
public import NearCube.SupportCoords
public import NearCube.StrictTest
public import NearCube.ResidualScale
public import NearCube.EdgeChoice
public import NearCube.FixedDepth
public import NearCube.LimitingEither

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {z x : Euc n} {w : Word n} {i j : Fin n} {A r : ℝ}

theorem missed_test (hn : 2 ≤ n) (pl : placed K z r) (hr : 2/3 ≤ r) (hr' : r < 1)
    (hx : x ∈ frontier K) (hc : endpointCell w z r i 0 x)
    (ha : 0 ≤ A) (ha' : A < 2*(1-r))
    (miss : ¬ Illuminates K (inward w (edgeTest w z r i j A)) x) :
    depth w x j < r ∧ barrier K w r i j A x := by
  obtain ⟨u,hne,hs,hmiss⟩ := missed_functional pl.1 hx
    (edge_test_nonzero hn pl hr ha' w i j) miss
  have hxK := pl.1.frontier_subset hx
  have h0 : 0 ≤ r := by linarith
  have hbox := support_box pl.2.1 h0 hs
  obtain ⟨t,ht,ht',hb⟩ := residual_scale hr hr' ha ha'
  exact ⟨strict_test pl hr hr' hxK hc hne hs hbox hmiss ht ht' hb,
    barrier_of_test pl.2.2.1 pl.2.2.2 hr hr' (center_bounds h0 pl.2.1 pl.2.2.1 w)
      ha ha' hxK hne hs hbox hmiss⟩

theorem limited_of_cluster (hn : 2 ≤ n) (pl : placed K z r) (hr : 2/3 ≤ r) (hr' : r < 1)
    (ha : 0 ≤ A) (ha' : A < 2*(1-r)) (hc : x ∈ cluster K w z r i A) :
    limited K w r i A x := by
  have h (j : Fin n) (hj : j ≠ i) : depth w x j < r ∧ barrier K w r i j A x := by
    have hh := hc.2.2.1 j hj
    rw [no_perturbation] at hh
    exact missed_test hn pl hr hr' hc.1 hc.2.1 ha ha' hh
  exact ⟨pl.1.frontier_subset hc.1, fun l hl => (h l hl).1, fun j hj => (h j hj).2⟩

theorem representatives_exist (hn : 2 ≤ n) (pl : placed K z r)
    (hr : 2/3 ≤ r) (hr' : r < 1) (heq : illuminationNumber K = 2^n) :
    Nonempty (Representatives K r) := by
  let i : Fin n := ⟨0, by omega⟩
  choose p hp hm using fun w : Word n => designated pl hr hr' heq w i
  have he : 0 < 2*(1-r) := by linarith
  have hf (w : Word n) : fixedPointAt K w r (p w) := by
    have hi := missed_test hn pl hr hr' (hp w).1 (hp w).2.1 le_rfl he (hm w)
    have h := limited_of_cluster hn pl hr hr' le_rfl he (hp w)
    refine ⟨h.1, fun l => ?_, fun j => ?_⟩
    · by_cases hl : l = i
      · exact hl.symm ▸ hi.1
      · exact h.2.1 l hl
    · by_cases hj : j = i
      · subst j
        exact hi.2
      · simpa only [barrier, ite_self] using h.2.2 j hj
  refine ⟨p,hf,fun w l => ?_⟩
  exact (fixed_depth pl.2.2.1 pl.2.2.2 hr hr' (hf w) l).symm

theorem limits_miss (pl : placed K z r) (hr : 2/3 ≤ r) (hr' : r < 1)
    (heq : illuminationNumber K = 2^n) (w : Word n) (i : Fin n)
    (ha : 0 ≤ A) (ha' : A ≤ 2*(1-r)) (v : Euc n) :
    ∃ x ∈ edgeLimits K w z r i A, ¬ Illuminates K v x :=
  limiting_either hr hr' pl.1 v fun _ hp => endpoint_miss pl hp ha ha' heq w i v

end NearCube
