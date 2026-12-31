-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PerfectChoice
public import NearCube.PerfectRadii

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {S T P U : Finset (Word m)} {v u w : Word m}
  {i j : Fin m} {c : Bool} {F : Set (Euc m)} {r : Word m → Coords m}
  {x z : Euc m} {a b : Coords m} {δ : ℝ}

def towardCode (P : Finset (Word m)) (δ : ℝ) (v : Word m) : Coords m :=
  fun j => if flipAt v j ∈ P then 1 else δ

def sideLights (P : Finset (Word m)) (c : Bool) (δ : ℝ) : Finset (Euc m) :=
  (colorClass m (!c) \ P).image fun v => inwardAt v (towardCode P δ v)

theorem toward_pos (P : Finset (Word m)) (hd : 0 < δ) (v : Word m) (i : Fin m) :
    0 < towardCode P δ v i := by
  unfold towardCode; split <;> positivity

theorem toward_lights (hm : 3 ≤ m) (hF : openBody F) (hp : perfectPacking P)
    (hd : 0 < δ) (hz : z ∈ F) (hv : hasPreference F z v)
    (hc : oddWord v = c) (h : v ∉ P) (hi : flipAt v i ∈ P)
    (hj : j ≠ i) (hg : δ < edgeGap v z j) :
    ∃ d ∈ sideLights P c δ, Illuminates F d z := by
  have hj' : flipAt v j ∉ P := fun h' => hj (perfect_one hp _ _ _ h' hi)
  let w := towardCode P δ (flipAt v j)
  have hw : ∀ k, 0 < w k := toward_pos _ hd _
  obtain ⟨l,hl⟩ := perfect_neighbor hp hj'
  have hn : l ≠ j := by rintro rfl; rw [flip_twice] at hl; contradiction
  have hmem : flipAt v j ∈ colorClass m (!c) \ P :=
    Finset.mem_sdiff.mpr ⟨by simp [hc],hj'⟩
  have hx : pointsIn (flipAt v j) (inwardAt (flipAt v j) w) := ⟨w,hw,rfl⟩
  refine ⟨_,Finset.mem_image_of_mem (fun u => inwardAt u (towardCode P δ u)) hmem,
    serves_light hF.1 hz (points_ne (by omega) hx)
      (serves_neighbor hF.2.1 hF.2.2 (hF.2.1 hz) hv hw ?_ ⟨l,hn,?_⟩)⟩
  · simpa [w,towardCode,flip_twice,h] using hg.le
  simp [w,towardCode,hl]

theorem opposite_choice (hF : openBody F) (hc : colorClass m c ⊆ absent F)
    (hz : z ∈ F) (h : ¬ ∃ v, oddWord v = c ∧ hasPreference F z v) :
    ∃ v, oddWord v = !c ∧ trialAgrees v z ∧ ∀ w, hasPreference F z w → w = v := by
  have other (v) (hv : hasPreference F z v) : oddWord v = !c := by
    have hn : oddWord v ≠ c := fun he => h ⟨v,he,hv⟩
    cases he : oddWord v <;> cases c <;> simp [he] at hn ⊢
  by_cases hs : ∃ v, hasPreference F z v
  · obtain ⟨v,hv⟩ := hs
    refine ⟨v,other v hv,(open_preference hF.2.1 hF.2.2 (hF.2.1 hz) hv).2.2,?_⟩
    intro w hw
    by_contra hne
    obtain ⟨i,rfl,_⟩ := open_two hF.2.1 hF.2.2 (hF.2.1 hz) hv hw (Ne.symm hne)
    exact h ⟨_,by simp [other v hv],hw⟩
  push Not at hs
  obtain ⟨v,hv⟩ := agrees_exists z
  by_cases he : oddWord v = c
  · have hn : z ≠ cubeCorner v := fun h' =>
      (Finset.mem_filter.mp (hc (in_color.mpr he))).2 (h' ▸ hz)
    have hg : ∃ i, z i ≠ cubeCorner v i := by
      by_contra! ht
      exact hn (by ext i; exact ht i)
    obtain ⟨i,hi⟩ := hg
    exact ⟨flipAt v i,by simp [he],agrees_flip hv (abs_pos.mpr (sub_ne_zero.mpr hi)),
      fun w hw => (hs w hw).elim⟩
  exact ⟨v,by cases hh : oddWord v <;> cases c <;> simp [hh] at he ⊢,hv,
    fun w hw => (hs w hw).elim⟩

end NearCube
