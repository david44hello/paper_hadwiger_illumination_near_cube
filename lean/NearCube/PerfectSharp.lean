-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PerfectBound

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n l : ℕ} {K : Set (Euc n × Euc m)} {F : Set (Euc m)}
  {p : Euc n} {z : Euc m} {b : Word n} {v u : Word m}
  {D : Word n → Finset (Euc m)} {χ : Word n → Bool}

theorem cube_product_lower (hn : 1 ≤ n) (hF : IsConvexBody F) :
    2^n * illuminationNumber F ≤ illuminationNumber (unitCube n ×ˢ F) := by
  haveI : Nontrivial (Euc n) := by
    refine ⟨⟨cubeCorner (fun _ => false),cubeCorner (fun _ => true),fun h => ?_⟩⟩
    have h0 := congrArg (fun v : Euc n => v ⟨0,hn⟩) h
    change (0:ℝ) = 1 at h0
    norm_num at h0
  have hQ := (witness_unitCube_isConvexBody n).1
  have hK := hQ.prod hF
  obtain ⟨L,he,hl⟩ := exists_minLights_attained hK hK.frontier_subset
  let f := fun d : Euc n × Euc m => trialWord d.1
  have h (b : Word n) : illuminationNumber F ≤ (L.filter fun d => f d = b).card := by
    have hb : cubeCorner b ∈ frontier (unitCube n) := by
      apply hQ.extremePoints_subset_frontier
      rw [unitCube_extremePoints_eq]
      exact ⟨b,rfl⟩
    suffices hu : IlluminatesSet F ((L.filter fun d => f d = b).image Prod.snd) (frontier F) from
      (minLights_le_of_illuminatesSet hu).trans Finset.card_image_le
    intro z hz
    have hmem : (cubeCorner b,z) ∈ frontier (unitCube n ×ˢ F) := by
      rw [hK.frontier_eq_sdiff,interior_prod_eq]
      exact ⟨⟨cubeCorner_mem_unitCube b,hF.frontier_subset hz⟩,fun hh => hz.2 hh.2⟩
    obtain ⟨d,hd,_,t,ht,hi⟩ := hl _ hmem
    rw [interior_prod_eq] at hi
    have h1 : cubeCorner b + t • d.1 ∈ interior (unitCube n) := hi.1
    have h2 : z + t • d.2 ∈ interior F := hi.2
    have hb' : Illuminates (unitCube n) d.1 (cubeCorner b) :=
      ⟨fun he => hb.2 (by simpa [he] using h1),t,ht,h1⟩
    have hlabel : f d = b := by
      have ha := (trial_agrees (Subset.refl _) hb').1
      funext i
      cases hi' : b i
      · exact (ha i).1 (by simp [cubeCorner,hi'])
      exact (ha i).2 (by simp [cubeCorner,hi'])
    exact ⟨d.2,Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mpr ⟨hd,hlabel⟩),
      fun he => hz.2 (by simpa [he] using h2),t,ht,h2⟩
  change 2^n * illuminationNumber F ≤ minLights _ _
  rw [← he,Finset.card_eq_sum_card_fiberwise (s := L) (t := Finset.univ) (f := f)
    (fun _ _ => Finset.mem_univ _)]
  simpa [Word] using Finset.sum_le_sum (s := Finset.univ) (fun b _ => h b)

theorem sharp_code_bodies {q : ℕ} (hm : 3 ≤ m) (ho : Odd m) {P : Finset (Word m)}
    (hp : perfectPacking P) (hq : 2^(m-1)/(m+1) = q) :
    (∃ F : Set (Euc m), flatExample F ∧ absent F = Finset.univ ∧
      illuminationNumber F = 2^(m-1)+q) ∧
    (∀ c, ∃ F : Set (Euc m), flatExample F ∧ absent F = colorClass m c ∧
      illuminationNumber F = 2^(m-1)+q) := by
  have hmax : q ≤ codeSize (m-1) := by
    cases m with
    | zero => omega
    | succ n =>
      rw [← hq,← perfect_parity hm ho hp false,Nat.mul_div_cancel_left _ (by omega),
        Nat.succ_sub_one]
      exact projected_max (perfect_one hp) false
  refine ⟨?_,parity_example hm hmax⟩
  have hpow : (2:ℕ)^m = 2 * 2^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have hdiv : q ≤ 2^(m-1)/m := by
    rw [← hq]
    exact Nat.div_le_div_left (by omega) (by omega)
  obtain ⟨F,hF,h1,_,h2⟩ := joint_example hm (le_refl (2^(m-1))) (h := 2^m)
    (by omega) (by omega) hmax hdiv
  exact ⟨F,hF,by rw [← Finset.card_eq_iff_eq_univ]; simpa [Word] using h1,by omega⟩

end NearCube
