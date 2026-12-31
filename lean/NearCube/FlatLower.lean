-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatChoose
public import NearCube.FlatPenalty

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

variable {V : CutPool m}

theorem choose_pool (hm : 3 ≤ m) (hr : cutRadii S r) :
    ∃ V : CutPool m, poolPositive V ∧ poolServes S r V ∧
      V.card ≤ illuminationNumber (cutBody S r) := by
  have hF := cut_body hm hr
  haveI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨U,hu,hU⟩ := exists_minLights_attained hF hF.frontier_subset
  have hall : IlluminatesSet (cutBody S r) U (cutBody S r) :=
    illuminates_of_illuminates_extremePoints hF
      (fun x hx => hU x (hF.extremePoints_subset_frontier hx))
  obtain ⟨g,hg,hg'⟩ := spare_directions (F := cutBody S r) U (cutTargets S r)
  let f := fun d => (trialWord d,g d)
  refine ⟨U.image f,?_,?_,Finset.card_image_le.trans (le_of_eq hu)⟩
  · intro p hp
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hp
    exact hg d
  intro v i
  obtain ⟨d,hd,hl⟩ := hall _ (cut_tip_mem hr v i)
  exact ⟨f d,Finset.mem_image_of_mem f hd,hg' _ hd _ (cut_target S r v i) hl⟩

theorem cuts_lower (hm : 3 ≤ m) (hr : cutRadii S r) :
    2^m ≤ illuminationNumber (cutBody S r) + cutSave S r := by
  obtain ⟨V,hp,hl,hc⟩ := choose_pool hm hr
  have hd := cut_penalty_le (pool_covers hr hp hl)
  have hs := pool_size V
  have ha : unusedPool V ∈ S.powerset.filter (separated 2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (unused_subset (by omega) hp hl),
      unused_sep hp hl⟩
  have hh : (unusedPool V).card - cutPenalty S r (unusedPool V) ≤ cutSave S r :=
    Finset.le_sup (f := fun A => A.card - cutPenalty S r A) ha
  omega

end NearCube
