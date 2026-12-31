-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialObstruction
public import NearCube.TrialTight
public import NearCube.TrialCenter
public import NearCube.TrialAverage

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

/-- First obstruction in Theorem 17.4. -/
theorem ratio_obstruction (hk : 1 ≤ k) (hm : 2*k < m) (hr : 3*m ≤ 7*k) :
    obstructed m k := by
  apply trial_obstruction hk hm
  intro D hd hit
  obtain ⟨H,_,hc⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset (Fin m)).card by rw [Finset.card_fin]; omega)
  obtain ⟨v,_,hh⟩ := trial_center hit H hc (fun _ => false)
  exact (trial_average hk hm hr hd (trial_tight hm hit) v H hc).not_ge hh.le

end NearCube
