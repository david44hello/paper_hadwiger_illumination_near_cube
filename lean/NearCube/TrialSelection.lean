-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.Window
public import NearCube.BudgetMax
public import NearCube.MassBudget
public import NearCube.RowBudget

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem trial_selection (P : Representatives K r) (pl : placed K z r)
    (hr : 2/3 ≤ r) (hr' : r < 1)
    (win : ∀ w, P.tested i w → Window P i w)
    (bad : ∃ w, 1-r ≤ P.dep i w) :
    ∃ (w : Word n) (hw : P.tested i w) (ξ T : ℝ),
      let b := (win w hw).combo
      0 ≤ ξ ∧ ξ ≤ 1 ∧ (r-0.26)*T = (1-r)*(1-ξ) ∧
      b.cost ≤ 2*r+r*T ∧ b.mass ≤ T ∧ T < 0.82 ∧
      (∀ v, P.total i v ≤ (1-r)*(1+ξ)) ∧
      (∀ v hv, b.cost ≤ (win v hv).combo.cost) := by
  obtain ⟨a,ha,hmargin,hbig,hgreat⟩ := budget_max P i pl.2.2.1 hr hr' bad
  let I := {v : Word n // P.tested i v}
  have hne : (Finset.univ : Finset I).Nonempty := ⟨⟨a,ha⟩,Finset.mem_univ _⟩
  obtain ⟨⟨w,hw⟩,_,hmin⟩ := Finset.exists_min_image Finset.univ
    (fun v : I => (win v.val v.property).combo.cost) hne
  have hm (v : Word n) (hv : P.tested i v) :
      (win w hw).combo.cost ≤ (win v hv).combo.cost :=
    hmin ⟨v,hv⟩ (Finset.mem_univ _)
  have hcost := balance_upper (win a ha).combo ((win a ha).axis hmargin) (win a ha).near
  rw [edge_length P i a ha.1] at hcost
  have hr0 : 0 ≤ r := by linarith
  have he : 0 < 1-r := sub_pos.mpr hr'
  have hn : 0 ≤ (win a ha).combo.mass := by
    unfold Balance.mass offNorm
    positivity
  obtain ⟨_,hξ,hξ',ht,hl,hmass,htu⟩ := row_budget hr he (by ring) hbig hn
    (balance_lower (win a ha).combo hr0 pl.2.1) hcost (hm a ha)
    (balance_lower (win w hw).combo hr0 pl.2.1)
  refine ⟨w,hw,(P.total i a-(1-r))/(1-r),(2*(1-r)-P.total i a)/(r-0.26),
    hξ,hξ',ht,hl,hmass,htu,?_,hm⟩
  intro v
  rw [mul_add,mul_one,mul_div_cancel₀ _ he.ne']
  linarith only [hgreat v]

end NearCube
