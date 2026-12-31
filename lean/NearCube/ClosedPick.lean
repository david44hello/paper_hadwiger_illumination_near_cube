-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ClosedWeights
public import NearCube.ClosedNeighbor

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {v u c : Word m}
  {i j : Fin m} {a : Coords m} {δ : ℝ}

variable {π : Word m → Fin m}

theorem single_pick (hm : 3 ≤ m) (hF : F ∈ faceFamily m 1) (hc : cubeCorner c ∉ F)
    (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hgap : ∀ v, cubeCorner v ∉ F → ∀ z ∈ F, ∃ i, δ ≤ edgeGap v z i)
    (hπ : ∀ v, v ≠ c → flipAt v (π v) ≠ c)
    (ht : ∀ v, v ≠ c → π (flipAt v (π v)) ≠ π v)
    (hz : z ∈ F.extremePoints ℝ) :
    ∃ v, v ≠ c ∧ Illuminates F (singleLights F c π δ v) z := by
  by_cases hcorner : ∃ u, z = cubeCorner u
  · obtain ⟨u,rfl⟩ := hcorner
    exact ⟨u,fun he => hc (he ▸ hz.1),corner_light hm hF hd hd' hz.1⟩
  push Not at hcorner
  have single (v) (hv : v ≠ c) (hva : trialAgrees v z)
      (hu : ∀ u, hasPreference F z u → u = v) :
      Illuminates F (singleLights F c π δ v) z := by
    have hp : pointsIn v (singleLights F c π δ v) := ⟨_,single_positive hd v,rfl⟩
    exact serves_light (face_body le_rfl (by omega) hF) hz.1 (points_ne (by omega) hp)
      (serves_unique (hF.2.2.1 hz.1) hp hva hu)
  have turn (v) (hv : hasPreference F z v) (i : Fin m) (hi : δ ≤ edgeGap v z i)
      (hn : flipAt v i ≠ c) (hπi : π (flipAt v i) ≠ i)
      (he : v = c ∨ cubeCorner (flipAt v i) ∉ F) :
      ∃ v, v ≠ c ∧ Illuminates F (singleLights F c π δ v) z := by
    refine ⟨_,hn,closed_neighbor hm hF hz hcorner hv
      (single_positive hd (flipAt v i)) ?_ hπi (single_heavy hπ hn)⟩
    unfold singleWeights
    split
    · rename_i h
      simpa [flip_twice,he.resolve_right (not_not.mpr h)] using hi
    simpa [hπi.symm] using hi
  by_cases ho : hasPreference F z c
  · obtain ⟨i,hi⟩ := hgap c hc z hz.1
    have hn : flipAt c i ≠ c := by
      intro he
      have h := congrFun he i
      cases hh : c i <;> simp [flipAt,hh] at h
    exact turn c ho i hi hn (fun he => hπ _ hn (by rw [he,flip_twice])) (Or.inl rfl)
  by_cases hex : ∃ v, hasPreference F z v
  case neg =>
    obtain ⟨v,hv⟩ := agrees_exists z
    by_cases he : v = c
    · subst v
      obtain ⟨i,hi⟩ := hgap c hc z hz.1
      have hn : flipAt c i ≠ c := by
        intro he
        have h := congrFun he i
        cases hh : c i <;> simp [flipAt,hh] at h
      exact ⟨_,hn,single _ hn (agrees_flip hv (hd.trans_le hi)) (fun u hu => (hex ⟨u,hu⟩).elim)⟩
    exact ⟨_,he,single _ he hv (fun u hu => (hex ⟨u,hu⟩).elim)⟩
  obtain ⟨v,hv⟩ := hex
  have hv' : v ≠ c := fun he => ho (he ▸ hv)
  by_cases hu : ∀ u, hasPreference F z u → u = v
  · exact ⟨v,hv',single _ hv' (closed_agrees (closed_gap_strict hF hz hcorner hv)) hu⟩
  push Not at hu
  obtain ⟨u,hu,hne⟩ := hu
  have hu' : u ≠ c := fun he => ho (he ▸ hu)
  obtain ⟨i,rfl,hedge⟩ := closed_pair hF hz hcorner hv hu (Ne.symm hne)
  have hpin (w) (hw : hasPreference F z w) (h : edgePoint w i z) : δ ≤ edgeGap w z i := by
    obtain ⟨j,hj⟩ := hgap w (closed_absent hF.2.2.1 hw) z hz.1
    by_cases he : j = i
    · exact he ▸ hj
    have hn := hd.trans_le hj
    simp [edgeGap,h.2 j he] at hn
  by_cases h : π (flipAt v i) = i
  · exact turn _ hu i (hpin _ hu (edge_point_flip hedge)) (by rwa [flip_twice])
      (by rw [flip_twice]; intro hh; exact ht v hv' (by rw [hh,h]))
      (Or.inr (by rw [flip_twice]; exact closed_absent hF.2.2.1 hv))
  exact turn _ hv i (hpin _ hv hedge) hu' h (Or.inr (closed_absent hF.2.2.1 hu))

end NearCube
