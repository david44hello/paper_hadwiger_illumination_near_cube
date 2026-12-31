-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ClosedPair

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {v u c : Word m}
  {i j : Fin m} {a : Coords m} {δ : ℝ}

theorem closed_neighbor (hm : 3 ≤ m) (hF : F ∈ faceFamily m 1)
    (hz : z ∈ F.extremePoints ℝ) (hne : ∀ u, z ≠ cubeCorner u)
    (hv : hasPreference F z v) {w : Coords m} (hw : ∀ k, 0 < w k)
    (hi : w i ≤ edgeGap v z i) (hji : j ≠ i) (hj : w j = 1) :
    Illuminates F (inwardAt (flipAt v i) w) z := by
  have hZ := hF.2.2.1 hz.1
  have hg := (hw i).trans_le hi
  have hd : pointsIn (flipAt v i) (inwardAt (flipAt v i) w) := ⟨_,hw,rfl⟩
  refine serves_light (face_body le_rfl (by omega) hF) hz.1 (points_ne (by omega) hd)
    (serves_of_agrees hZ hd (agrees_flip (closed_agrees (closed_gap_strict hF hz hne hv)) hg) ?_)
  intro a hb hl u hu hne'
  have huv : u = v := by
    by_contra h
    obtain ⟨l,rfl,hc⟩ := closed_pair hF hz hne hv ⟨a,hb,hl,hu⟩ (Ne.symm h)
    have hil : i ≠ l := by rintro rfl; contradiction
    simp [edgeGap,hc.2 i hil] at hg
  subst u
  have ha := closed_loss hF hb hu hl
  refine open_third hm hu hw (fun l => hl.trans_le (ha l).1) hji.symm ?_
  have hi' : |a i| * edgeGap v z i ≤ loss a z := by
    rw [preferred_loss hZ hu]
    exact Finset.single_le_sum
      (f := fun k => |a k| * edgeGap v z k)
      (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ _)
  rw [hj,mul_one]
  exact ((mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans hi').trans (ha j).1

end NearCube
