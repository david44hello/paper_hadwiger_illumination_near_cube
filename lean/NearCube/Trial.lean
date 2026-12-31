-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeBounds
public import NearCube.RowMass
public import NearCube.MassBudget
public import NearCube.TrialSurplus

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {z x : Euc n} {w : Word n} {i : Fin n} {A r : ℝ}

/-- The cost of one tested edge controls deviations on all the other edges. -/
theorem trial_row_bound (P : Representatives K r)
    (pl : placed K z r) (hr : 2/3 ≤ r) (hr' : r < 1)
    (W : Window P i w) {X : Set (Euc n)} (b : Balance K X i)
    {ξ T : ℝ} (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (ht : (r-0.26)*T = (1-r)*(1-ξ)) (hl : b.cost ≤ 2*r+r*T)
    (hm : b.mass ≤ T) (htu : T < 0.82)
    (hd : ∀ v, P.total i v ≤ (1-r)*(1+ξ)) (hcost : b.cost ≤ W.combo.cost)
    (low : 0.75*W.combo.residue b.row ≤ W.combo.cost+b.cost -
      2*(2*r+(r-0.26)*T)+0.25*(W.combo.mass+b.mass)) :
    (1-r)*(0.069+0.59*ξ) < form b.row (P.pts w) - form b.row (P.pts (flipAt w i))
      + 1.5*P.margin i w - (1-(1-r)/2)*b.cost := by
  obtain ⟨hf,hoff,_⟩ := balance_row b
  have htot : P.total i w ≤ 2*(1-r) := by
    refine (hd w).trans ?_
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr'.le) (sub_nonneg.mpr hξ')]
  have hu := selected_cross_upper P W htot hf (by linarith)
  have hpos : 0 ≤ r := by linarith
  exact trial_surplus hr (sub_pos.mpr hr') (by ring) hξ hξ' ht hl hcost
    (balance_lower b hpos pl.2.1) (balance_lower W.combo hpos pl.2.1) hu low

theorem row_extremes (hK : IsConvexBody K) {X : Set (Euc n)} (b : Balance K X i) :
    ∃ a d : ℝ, d - a ≤ b.cost ∧
      (∀ y ∈ K, form b.row y ≤ d) ∧ ∀ y ∈ K, a ≤ form b.row y := by
  have hcont := (form b.row).continuous_of_finiteDimensional.continuousOn (s := K)
  obtain ⟨x,hx,hu⟩ := hK.isCompact.exists_isMaxOn hK.nonempty hcont
  obtain ⟨y,hy,hl⟩ := hK.isCompact.exists_isMinOn hK.nonempty hcont
  exact ⟨_,_,(balance_row b).2.2 _ hx _ hy,fun _ ha => hu ha,fun _ ha => hl ha⟩

end NearCube
