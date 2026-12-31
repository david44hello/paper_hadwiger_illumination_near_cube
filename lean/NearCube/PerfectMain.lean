-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PerfectClaims
public import NearCube.SevenPerfect

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem seven_limit : parityLimit 7 false 72 := by
  intro F c hF hc _
  obtain ⟨r,hr⟩ := choose_radii hF
  obtain ⟨P,hp,hd⟩ := seven_disjoint (cut_bad_separated (by decide) (edge_cut_radii hF hr))
  have h := perfect_bound (by decide) (by decide) hF hr hc hp
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd,Finset.card_empty,add_zero] at h
  exact h

/-- Theorem 23.3, the two sharp dimensions, including product sharpness. -/
theorem perfect_exact :
    (edgeLimit 3 false 5 ∧ sharpEdges 3 5) ∧ (edgeLimit 7 false 72 ∧ sharpEdges 7 72) := by
  have h3 : edgeLimit 3 false 5 := perfect_general_bounds (le_refl 2) (by decide) false
  have h7 : edgeLimit 7 false 72 := edge_limit_of_parity (by decide) seven_limit
  exact ⟨⟨h3,sharp_perfect (m := 3) (le_refl 2) (by decide) h3⟩,
    h7,sharp_perfect (m := 7) (by decide : 2 ≤ 3) (by decide) h7⟩

end NearCube
