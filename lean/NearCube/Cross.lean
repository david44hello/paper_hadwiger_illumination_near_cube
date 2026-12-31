-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Trial
public import NearCube.CrossSingle
public import NearCube.CrossLower
public import NearCube.EdgePoints

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {z : Euc n} {w : Word n} {i : Fin n} {r : ℝ}

/-- Test each support and the opposite multiple of the trial row
on a pair selected by the signs of their residual. -/
theorem edge_surplus (P : Representatives K r) (W : Window P i w)
    (pl : placed K z r) (hr : 2/3 ≤ r) (hr' : r < 1)
    {X : Set (Euc n)} (b : Balance K X i)
    {ξ T : ℝ} (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (ht : (r-0.26)*T = (1-r)*(1-ξ)) (hl : b.cost ≤ 2*r+r*T)
    (hm : b.mass ≤ T) (htu : T < 0.82)
    (hd : ∀ v, P.total i v ≤ (1-r)*(1+ξ)) (hcost : b.cost ≤ W.combo.cost) :
    (1-r)*(0.069+0.59*ξ) < form b.row (P.pts w) - form b.row (P.pts (flipAt w i))
      + 1.5*P.margin i w - (1-(1-r)/2)*b.cost := by
  refine trial_row_bound P pl hr hr' W b hξ hξ' ht hl hm htu hd hcost ?_
  obtain ⟨a,d,hwidth,hupper,hlower⟩ := row_extremes pl.1 b
  have hrow := balance_row b
  refine cross_lower W.combo b.row hwidth hrow.2.1 ?_
  intro j
  have hlen : 2*r+(r-0.26)*T = 2 - (1-r)*(1+ξ) := by rw [ht]; ring
  rw [hlen]
  exact cross_single hrow.1 (W.inside (W.combo.mem j)) (W.combo.support j)
    hupper hlower (row_points P pl.2.2.1 hd)

end NearCube
