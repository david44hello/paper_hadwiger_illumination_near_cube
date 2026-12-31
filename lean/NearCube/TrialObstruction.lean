-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialProfile
public import NearCube.TrialBody
public import NearCube.TrialAgrees
public import NearCube.TrialNormalize

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

theorem trial_obstruction (hk : 1 ≤ k) (hm : 2*k < m)
    (hbad : ∀ D : Word m → Coords m, trialWeights D → trialHits D k → False) :
    obstructed m k := by
  haveI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have exists_body (b : Trial m k) :
      ∃ F, IsPolytope F ∧ IsConvexBody F ∧ F ∈ faceFamily m k ∧
        trialPoint b.1.val b.2.1 (fun i => (b.2.2 i).val) ∈ F ∧
        trialSupports b.1.val b.2.1 (fun i => (b.2.2 i).val) F := by
    obtain ⟨p,hs,hc⟩ := trial_profile b.1.val b.2.1 (fun i => (b.2.2 i).val)
      (fun i => (b.2.2 i).property) k
    exact ⟨hull p,trial_body hk hm b.1.val b.1.property _ _ p hs hc⟩
  choose F hp hb hf hx hs using exists_body
  refine ⟨Set.range F,Set.finite_range _,?_,?_,?_⟩
  · rintro _ ⟨b,rfl⟩
    exact hf b
  · rintro _ ⟨b,rfl⟩
    exact ⟨hp b,hb b⟩
  intro V hv hV
  have hpass : passes k V := by
    intro H hH w t ht
    let b : Trial m k := ⟨⟨H,hH⟩,w,fun i => ⟨t i,ht i⟩⟩
    have hl : IlluminatesSet (F b) V (F b) :=
      illuminates_of_illuminates_extremePoints (hb b)
        (fun x hu => hV.2 _ (Set.mem_range_self b) x ((hb b).extremePoints_subset_frontier hu))
    obtain ⟨d,hd,he⟩ := hl _ (hx b)
    obtain ⟨h1,h2⟩ := trial_agrees (hf b).2.2.1 he
    refine ⟨d,hd,h1,h2,?_⟩
    intro a ha
    have hne : trialCoeff H w a ≠ 0 := by
      have hlt : H.card < (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_fin]; omega
      obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      intro hz
      have he' := congrFun hz i
      cases hh : w i <;> norm_num [trialCoeff,hi,trialSign,hh] at he'
    exact trial_strict hne (hs b a ha) he
  obtain ⟨D,hD,h⟩ := trial_normalize hk hm hv hpass
  exact hbad D hD h

theorem no_universal_of_obstructed (h : obstructed m k) (V : Finset (Euc m))
    (hv : V.card ≤ 2^m) : ¬ universal (faceFamily m k) V := by
  obtain ⟨C,_,hC,_,hh⟩ := h
  exact fun hu => hh V hv ⟨hu.1,fun F hf => hu.2 F (hC hf)⟩

end NearCube
