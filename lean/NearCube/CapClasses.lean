-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Intrinsic
public import NearCube.CapLower

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {p r : ℝ}

theorem cap_interval (h : capRange p) :
    1/Real.sqrt 2 ≤ 1-2*p ∧ 0.7071 < 1-2*p ∧ 1-2*p < 1 := by
  have := root_interval.1
  obtain ⟨h1,h2⟩ := h
  constructor
  · linarith
  constructor <;> linarith

theorem concentric_le_one (hn : 0 < n) (hr : r ∈ concentricFactors K) : r ≤ 1 := by
  obtain ⟨hp,G,hi,ho⟩ := hr
  let x : Euc n := WithLp.toLp 2 (fun _ => r)
  have hx : x ∈ box 0 r := by
    intro i
    change |r - 0| ≤ r
    simp [abs_of_pos hp]
  have hh := ho (hi hx) ⟨0,hn⟩
  change |r - 0| ≤ 1 at hh
  simpa [abs_of_pos hp] using hh

theorem concentric_bdd (hn : 0 < n) (K : Set (Euc n)) : BddAbove (concentricFactors K) :=
  ⟨1,fun _ => concentric_le_one hn⟩

theorem distance_level_sub (hn : 0 < n) (hp : capRange p) :
    distanceLevel n p ⊆ concentricLevel n p := by
  rintro K ⟨hb,hc,hd⟩
  have hpos : 0 < 1 - 2*p := by linarith [(cap_interval hp).2.1]
  refine ⟨hb,hc,csSup_le ?_ ?_⟩
  · exact ⟨_,by have := root_interval.1; linarith, hc⟩
  intro a ha
  have hu := concentric_le_one hn ha
  obtain ⟨ha,G,hi,ho⟩ := ha
  have ht : cubeDistance K ≤ a⁻¹ := by
    apply distance_le_of_inner hb ((one_le_inv₀ ha).mpr hu) (G := G) (z := 0) _ ho
    rwa [inv_inv]
  exact (inv_le_inv₀ hpos ha).mp (hd.trans ht)

end NearCube
