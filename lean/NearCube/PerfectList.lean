-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PerfectPool
public import NearCube.PerfectSimple

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {S T P U : Finset (Word m)} {v u w : Word m}
  {i j : Fin m} {c : Bool} {F : Set (Euc m)} {r : Word m → Coords m}
  {x z : Euc m} {a b : Coords m} {δ : ℝ}

variable {V : CutPool m}

def oppositeLights (D : Finset (Euc m)) (c : Bool) : Prop :=
  ∀ v, oddWord v = !c → ∃ d ∈ D, pointsIn v d

def parityList (F : Set (Euc m)) (c : Bool) (D : Finset (Euc m)) : Prop :=
  oppositeLights D c ∧ IlluminatesSet F D F

theorem perfect_reserved (hV : FixedPool P (absent F) r V) (hd : 0 < δ) (c : Bool) :
    oppositeLights (poolLights V ∪ sideLights P c δ) c := by
  intro v hv
  by_cases hp : v ∈ P
  · obtain ⟨d,hu,h⟩ := pooled_light hV.pos (hV.holds _ hp)
    exact ⟨d,Finset.mem_union_left _ hu,h⟩
  have hm : v ∈ colorClass m (!c) \ P := Finset.mem_sdiff.mpr ⟨in_color.mpr hv,hp⟩
  exact ⟨_,Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun u => inwardAt u (towardCode P δ u)) hm),
      _,toward_pos P hd v,rfl⟩

theorem perfect_light_list (hm : 3 ≤ m) (hF : openBody F) (hr : edgeRadii F r)
    (hc : colorClass m c ⊆ absent F) (hp : perfectPacking P)
    (hV : FixedPool P (absent F) r V) :
    ∃ δ, parityList F c (poolLights V ∪ sideLights P c δ) := by
  obtain ⟨δ,ht,hd⟩ := ((pool_tube hm hF hr hV).and
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin)).exists
  have hres := perfect_reserved hV hd c
  refine ⟨δ,hres,?_⟩
  intro z hz
  by_cases h : ∃ v, oddWord v = c ∧ hasPreference F z v
  case neg =>
    obtain ⟨v,hv,ha,hu⟩ := opposite_choice hF hc hz h
    obtain ⟨d,hd',hp'⟩ := hres _ hv
    exact ⟨d,hd',serves_light hF.1 hz (points_ne (by omega) hp')
      (serves_unique (hF.2.1 hz) hp' ha hu)⟩
  obtain ⟨v,hv,hpref⟩ := h
  by_cases he : v ∈ P
  · by_cases hu : ∀ w, hasPreference F z w → w = v
    · obtain ⟨d,hd',hp'⟩ := pooled_light hV.pos (hV.holds _ he)
      exact ⟨d,Finset.mem_union_left _ hd',serves_light hF.1 hz (points_ne (by omega) hp')
        (serves_unique (hF.2.1 hz) hp'
          (open_preference hF.2.1 hF.2.2 (hF.2.1 hz) hpref).2.2 hu)⟩
    push Not at hu
    obtain ⟨w,hw,hne⟩ := hu
    obtain ⟨i,hflip,_,hpt,_⟩ := open_two hF.2.1 hF.2.2 (hF.2.1 hz) hw hpref hne
    have hm' : w ∈ absent F := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(open_preference hF.2.1 hF.2.2 (hF.2.1 hz) hw).1⟩
    obtain ⟨d,h1,h2⟩ := ht w hm' i (hflip ▸ he) z hz
      (fun k hk => by simpa [edgeGap,hpt.2 k hk] using hd.le)
    exact ⟨d,Finset.mem_union_left _ h1,h2⟩
  obtain ⟨i,hi⟩ := perfect_neighbor hp he
  by_cases ht' : ∀ j, j ≠ i → edgeGap v z j ≤ δ
  · obtain ⟨d,h1,h2⟩ := ht v (hc (in_color.mpr hv)) i hi z hz ht'
    exact ⟨d,Finset.mem_union_left _ h1,h2⟩
  push Not at ht'
  obtain ⟨j,hj,hg⟩ := ht'
  obtain ⟨d,h1,h2⟩ := toward_lights hm hF hp hd hz hpref hv he hi hj hg
  exact ⟨d,Finset.mem_union_right _ h1,h2⟩

end NearCube
