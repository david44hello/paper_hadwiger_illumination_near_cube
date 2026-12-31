-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenOmitted

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {A : Finset (Word m)} {F : Set (Euc m)}
  {ρ δ : ℝ} {p q : Fin m} {P : Word m → OpenPlan m} {π : Word m → Fin m}
  {v u c : Word m} {i j k : Fin m} {z : Euc m}

variable (h : Configured A F ρ δ p q P π)

include h

theorem plan_turn (hz : z ∈ F) (hv : hasPreference F z v) (hc : edgePoint v i z)
    (ha : v ∉ A) (hb : flipAt v i ∉ A) (ht : π (flipAt v i) ≠ i) :
    ∃ u ∉ A, Illuminates F (inwardAt u (planWeights A F P π δ u)) z := by
  have hn : ¬ chosenLeaf A F P (flipAt v i) := by
    rintro ⟨c,hs,he⟩
    have hl : leafAt A ((P c).special c) (P c).first := hs.1.2 _
    rw [he] at hl
    have hi : i = (P c).first := by
      by_contra hne
      have hh := hl.2.2 i hne
      rw [flip_twice] at hh
      contradiction
    exact h.arrows.1 _ hb (hl.2.2 _ (by rw [← hi]; exact ht))
  have hmiss := (open_preference h.cube h.edges (h.cube hz) hv).1
  obtain ⟨j,hj⟩ := h.gap v hmiss z hz
  have he : j = i := by
    by_contra hij
    have hg := (h.small.1.trans_le h.small.2.1).trans hj
    simp [edgeGap,hc.2 j hij] at hg
  subst j
  apply plan_service h hz hv hb
  simp only [planWeights,dif_neg hn,if_neg (Ne.symm ht)]
  exact h.small.2.1.trans hj.le

theorem plan_center (hz : z ∈ F) (hv : hasPreference F z v) (hc : edgePoint v i z)
    (hs : starCenter A v) (ht : π v = i) :
    ∃ u ∉ A, Illuminates F (inwardAt u (planWeights A F P π δ u)) z := by
  have hh : activeStar A F v := ⟨hs,(open_preference h.cube h.edges (h.cube hz) hv).1⟩
  refine ⟨(P v).special v,(hs.2 _).1,?_⟩
  rw [plan_special hh]
  apply (h.valid v hh).2.2.2.2.2.1 z hz
  rw [← h.arrows.2.1 v hh,ht]
  exact hc

theorem plan_pair (hz : z ∈ F) (hv : hasPreference F z v) (hu : hasPreference F z u)
    (ha : v ∉ A) (hb : u ∉ A) (hne : v ≠ u) :
    ∃ u ∉ A, Illuminates F (inwardAt u (planWeights A F P π δ u)) z := by
  obtain ⟨i,rfl,_,hc,_⟩ := open_two h.cube h.edges (h.cube hz) hv hu hne
  by_cases h1 : π (flipAt v i) = i
  · by_cases h2 : π v = i
    · have hs := h.arrows.2.2 v ha (by rw [h2,h1])
      rw [h2] at hs
      exact hs.elim (fun hh => plan_center h hz hv hc hh h2)
        (fun hh => plan_center h hz hu (edge_point_flip hc) hh h1)
    exact plan_turn h hz hu (edge_point_flip hc) hb (by rw [flip_twice]; exact ha)
      (by rw [flip_twice]; exact h2)
  exact plan_turn h hz hv hc ha hb h1

theorem plan_cover (hz : z ∈ F) :
    ∃ u ∉ A, Illuminates F (inwardAt u (planWeights A F P π δ u)) z := by
  have one (v) (hv : v ∉ A) (hg : trialAgrees v z)
      (hp : ∀ w, hasPreference F z w → w = v) :
      ∃ u ∉ A, Illuminates F (inwardAt u (planWeights A F P π δ u)) z := by
    have hd : pointsIn v (inwardAt v (planWeights A F P π δ v)) := ⟨_,plan_pos h v,rfl⟩
    exact ⟨v,hv,serves_light h.body hz (points_ne (by have := h.dim; omega) hd)
      (serves_unique (h.cube hz) hd hg hp)⟩
  by_cases hex : ∃ v, hasPreference F z v
  · obtain ⟨v,hv⟩ := hex
    by_cases ha : v ∈ A
    · exact plan_omitted h hz hv ha
    by_cases hu : ∀ w, hasPreference F z w → w = v
    · exact one v ha (open_preference h.cube h.edges (h.cube hz) hv).2.2 hu
    push Not at hu
    obtain ⟨w,hw,hne⟩ := hu
    by_cases hb : w ∈ A
    · exact plan_omitted h hz hw hb
    exact plan_pair h hz hv hw ha hb (Ne.symm hne)
  obtain ⟨v,hv⟩ := agrees_exists z
  by_cases ha : v ∈ A
  · obtain ⟨i,hi⟩ := h.gap v (Finset.mem_filter.mp (h.missing ha)).2 z hz
    exact one _ (independent_flip h.independent ha i)
      (agrees_flip hv ((h.small.1.trans_le h.small.2.1).trans hi))
      (fun w hw => (hex ⟨w,hw⟩).elim)
  exact one v ha hv fun w hw => (hex ⟨w,hw⟩).elim

end NearCube
