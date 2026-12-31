-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ClosedPick
public import NearCube.FrameLightsCount

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {v u c : Word m}
  {i j : Fin m} {a : Coords m} {δ : ℝ}

/-- Removing any one missing corner still leaves a list covering an entire
closed-edge contact body, even when some edges meet it at endpoints only. -/
theorem closed_saving (hm : 3 ≤ m) (hF : F ∈ faceFamily m 1) (hc : cubeCorner c ∉ F) :
    ∃ V : Finset (Euc m), V.card < 2^m ∧ (0:Euc m) ∉ V ∧ IlluminatesSet F V F := by
  have hb := face_body le_rfl (by omega) hF
  obtain ⟨ρ,hρ,hρ',hg⟩ := uniform_corner_gap hb (absent F) (Finset.Subset.refl _)
  obtain ⟨π,hπ,ht⟩ := single_arrows hm c
  let L := singleLights F c π (ρ/2)
  let S := Finset.univ.erase c
  have hp : 0 < ρ/2 := by linarith
  refine ⟨S.image L, Finset.card_image_le.trans_lt ?_,?_,?_⟩
  · change (Finset.univ.erase c).card < _
    simpa [Word] using Finset.card_erase_lt_of_mem (Finset.mem_univ c)
  · intro h
    obtain ⟨u,hu,h0⟩ := Finset.mem_image.mp h
    exact points_ne (by omega) (show pointsIn u (L u) from ⟨_,single_positive hp u,rfl⟩) h0
  apply illuminates_of_illuminates_extremePoints hb
  intro z hz
  have hgap (v) (hv : cubeCorner v ∉ F) (z) (hz : z ∈ F) : ∃ i, ρ/2 ≤ edgeGap v z i := by
    obtain ⟨i,hi⟩ := hg v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩) z hz
    exact ⟨i,hi.le⟩
  obtain ⟨v,hv,hvl⟩ := single_pick hm hF hc hp (by linarith) hgap hπ ht hz
  exact ⟨_,Finset.mem_image_of_mem L (Finset.mem_erase.mpr ⟨hv,Finset.mem_univ _⟩),hvl⟩

end NearCube
