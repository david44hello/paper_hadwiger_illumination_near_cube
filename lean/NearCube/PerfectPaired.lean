-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PerfectList
public import NearCube.OpenMain

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n l : ℕ} {K : Set (Euc n × Euc m)} {F : Set (Euc m)}
  {p : Euc n} {z : Euc m} {b : Word n} {v u : Word m}
  {D : Word n → Finset (Euc m)} {χ : Word n → Bool}

def lightPairs (D : Word n → Finset (Euc m)) : Finset (Euc n × Euc m) :=
  Finset.univ.biUnion fun b => (D b).image fun d => (diagonal b,d)

theorem light_pairs_card (hd : ∀ b, (D b).card ≤ l) : (lightPairs D).card ≤ 2^n*l := by
  unfold lightPairs
  refine Finset.card_biUnion_le.trans ?_
  have h1 : (∑ _b : Word n, l) = 2^n*l := by simp [Word]
  rw [← h1]
  exact Finset.sum_le_sum fun b _ => Finset.card_image_le.trans (hd b)

theorem alternating_choice (ha : alternatingParity χ)
    (hp : ∀ b : Word n, p ≠ cubeCorner b) (v : Word m) :
    ∃ b, trialAgrees b p ∧ oddWord v = !χ b := by
  obtain ⟨b,hb⟩ := agrees_exists p
  by_cases hv : oddWord v = !χ b
  · exact ⟨b,hb,hv⟩
  have hn : ∃ i, p i ≠ cubeCorner b i := by
    by_contra! hh
    exact hp b (by ext i; exact hh i)
  obtain ⟨i,hi⟩ := hn
  refine ⟨flipAt b i,agrees_flip hb (i := i) (abs_pos.mpr (sub_ne_zero.mpr hi)),?_⟩
  rw [ha]
  cases h1 : oddWord v <;> cases h2 : χ b <;> simp [h1,h2] at hv ⊢

theorem alternating_paired (hm : 3 ≤ m) (hK : IsConvexBody K)
    (ho : K ⊆ unitCube n ×ˢ unitCube m)
    (he : ∀ p ∈ unitCube n, meetsOpenEdges (sliceAt K p))
    (ha : alternatingParity χ)
    (hd : ∀ b, parityList (sliceAt K (cubeCorner b)) (χ b) (D b))
    (hpz : (p,z) ∈ K) :
    ∃ uv ∈ lightPairs D, (∃ s : ℝ, 0 < s ∧ p + s • uv.1 ∈ interior (unitCube n)) ∧
      Illuminates (sliceAt K p) uv.2 z := by
  have hp := (ho hpz).1
  have hs := slice_family hK ho (he p hp)
  have hf := face_body (k := 1) le_rfl (by omega) hs
  suffices h : ∃ b, trialAgrees b p ∧ ∃ d ∈ D b, Illuminates (sliceAt K p) d z by
    obtain ⟨b,hb,d,hd',hl⟩ := h
    exact ⟨(diagonal b,d),Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,
      Finset.mem_image_of_mem (fun d => (diagonal b,d)) hd'⟩,(open_base hp hb).1,hl⟩
  by_cases hb : ∃ b : Word n, p = cubeCorner b
  · obtain ⟨b,rfl⟩ := hb
    exact ⟨b,agrees_corner _,(hd b).2 z hpz⟩
  push Not at hb
  by_cases hu : ∀ v u, hasPreference (sliceAt K p) z v → hasPreference (sliceAt K p) z u → v = u
  · have hx : ∃ v, trialAgrees v z ∧ ∀ w, hasPreference (sliceAt K p) z w → w = v := by
      by_cases h : ∃ v, hasPreference (sliceAt K p) z v
      · obtain ⟨v,hv⟩ := h
        exact ⟨v,(open_preference hs.2.2.1 (he p hp) (ho hpz).2 hv).2.2,fun w hw => hu w v hw hv⟩
      obtain ⟨w,hw⟩ := agrees_exists z
      exact ⟨w,hw,fun v hv => (h ⟨v,hv⟩).elim⟩
    obtain ⟨v,hv,hv'⟩ := hx
    obtain ⟨b,hb',hc⟩ := alternating_choice ha hb v
    obtain ⟨d,hd',hin⟩ := (hd b).1 v hc
    exact ⟨b,hb',d,hd',serves_light hf hpz (points_ne (by omega) hin)
      (serves_unique (ho hpz).2 hin hv hv')⟩
  push Not at hu
  obtain ⟨v,u,hv,hu,hne⟩ := hu
  obtain ⟨i,_,_,_,hpin⟩ := open_two hs.2.2.1 (he p hp) (ho hpz).2 hv hu hne
  obtain ⟨b,hb⟩ := agrees_exists p
  obtain ⟨t,ht,ht',q,hq,heq⟩ := (open_base hp hb).2
  obtain ⟨x,hx,hx1,hx2⟩ := he _ (cubeCorner_mem_unitCube b) v i
  obtain ⟨d,hd',hill⟩ := (hd b).2 x hx
  exact ⟨b,hb,d,hd',serves_light hf hpz hill.1
    (open_transfer hK ht ht' heq ⟨hx1,hx2⟩ hx (he q hq) hpin hill)⟩

end NearCube
