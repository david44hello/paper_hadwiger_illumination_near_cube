-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenPreference
public import NearCube.Service

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)}
  {x z : Euc m} {v u : Word m} {i j : Fin m} {A : Finset (Word m)}

theorem points_ne (hm : 1 ≤ m) (hd : pointsIn v x) : x ≠ 0 := by
  obtain ⟨w,hw,rfl⟩ := hd
  intro h
  let k : Fin m := ⟨0,hm⟩
  have he := congrArg (fun p : Euc m => p k) h
  change trialSign v k * w k = 0 at he
  have := hw k
  cases h' : v k <;> simp [trialSign,h'] at he <;> linarith

theorem serves_light (hF : IsConvexBody F) (hz : z ∈ F) (hd : x ≠ 0)
    (hs : servesAt F z x) : Illuminates F x z := by
  by_cases hi : z ∈ interior F
  · exact illuminates_of_mem_interior hd hi
  by_contra hn
  obtain ⟨a,ha,hb,hg⟩ := fail_form hF (show z ∈ frontier F from ⟨subset_closure hz,hi⟩) hd hn
  exact (hs a ha hb).not_ge hg

theorem agrees_exists (z : Euc m) : ∃ v, trialAgrees v z := by
  refine ⟨fun i => decide (z i = 1),fun i => ⟨fun h => ?_,fun h => ?_⟩⟩ <;> simp [h]

theorem agrees_flip (ha : trialAgrees v z) (hi : 0 < edgeGap v z i) :
    trialAgrees (flipAt v i) z := by
  intro j
  by_cases hj : j = i
  · subst j
    constructor
    · intro h
      simp [edgeGap,cubeCorner,(ha i).1 h,h] at hi
    · intro h
      simp [edgeGap,cubeCorner,(ha i).2 h,h] at hi
  simpa [flipAt,hj] using ha j

theorem serves_of_agrees (hz : z ∈ unitCube m)
    (hd : pointsIn v x) (ha : trialAgrees v z)
    (hp : ∀ a, below F z a → 0 < loss a z → ∀ u, prefers a u → u ≠ v → form a x < 0) :
    servesAt F z x := by
  intro a hn hb
  obtain ⟨u,hu⟩ := preferred_vertex a
  have h0 : 0 ≤ loss a z := by
    rw [preferred_loss hz hu]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rcases h0.eq_or_lt with he | hl
  · exact zero_loss_inward hz hn he.symm hd ha
  by_cases he : u = v
  · subst u; exact preferred_inward hn hu hd
  exact hp a hb hl u hu he

theorem serves_unique (hz : z ∈ unitCube m)
    (hd : pointsIn v x) (ha : trialAgrees v z)
    (hp : ∀ u, hasPreference F z u → u = v) : servesAt F z x := by
  exact serves_of_agrees hz hd ha fun a hb hl u hu hne =>
    (hne (hp u ⟨a,hb,hl,hu⟩)).elim

theorem serves_neighbor (ho : F ⊆ unitCube m) (he : meetsOpenEdges F)
    (hz : z ∈ unitCube m) (hv : hasPreference F z v) {w : Coords m}
    (hw : ∀ k, 0 < w k) (hi : w i ≤ edgeGap v z i) (hj : ∃ j, j ≠ i ∧ 1 ≤ w j) :
    servesAt F z (inwardAt (flipAt v i) w) := by
  have hg := (hw i).trans_le hi
  refine serves_of_agrees hz ⟨w,hw,rfl⟩
    (agrees_flip (open_preference ho he hz hv).2.2 hg) ?_
  intro a hb hl u hu hne
  have huv : u = v := by
    by_contra h
    obtain ⟨j,rfl,_,hc,_⟩ := open_two ho he hz hv ⟨a,hb,hl,hu⟩ (Ne.symm h)
    have hij : i ≠ j := by rintro rfl; contradiction
    simp [edgeGap,hc.2 i hij] at hg
  subst u
  obtain ⟨j,hji,hj⟩ := hj
  refine preferred_adjacent hu hw ⟨j,hji,?_⟩
  have hi' : |a i| * edgeGap v z i ≤ loss a z := by
    rw [preferred_loss hz hu]
    exact Finset.single_le_sum
      (f := fun k => |a k| * edgeGap v z k)
      (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ _)
  exact ((mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans hi').trans_lt
    ((open_loss_strict ho he hb hu hl j).trans_le (le_mul_of_one_le_right (abs_nonneg _) hj))

theorem agrees_on_edge (ha : trialAgrees u z)
    (hi : ∀ k, k ≠ i → z k = cubeCorner v k) : u = v ∨ u = flipAt v i := by
  have he (k : Fin m) (hki : k ≠ i) : u k = v k := by
    cases h : v k
    · exact (ha k).1 (by simp [hi k hki,cubeCorner,h])
    · exact (ha k).2 (by simp [hi k hki,cubeCorner,h])
  by_cases h : u i = v i
  · left; exact funext fun k => if hk : k = i then hk.symm ▸ h else he k hk
  right
  funext k
  by_cases hk : k = i
  · subst k; cases h1 : u i <;> cases h2 : v i <;> simp_all [flipAt]
  simp [he k hk,flipAt,hk]

end NearCube
