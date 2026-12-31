-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenBase
public import NearCube.OpenLabels
public import NearCube.OpenEdgeSlice
public import NearCube.OpenSlice

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n : ℕ} {K : Set (Euc n × Euc m)} {A : Finset (Word n × Word m)}
  {p : Euc n} {z : Euc m} {b : Word n} {v u : Word m}
  {D : Word n → Word m → Euc m}

theorem paired_lit (hm : 3 ≤ m) (hK : IsConvexBody K)
    (ho : K ⊆ unitCube n ×ˢ unitCube m)
    (he : ∀ p ∈ unitCube n, meetsOpenEdges (sliceAt K p)) (hi : productIndependent A)
    (hD : ∀ b, positiveList (sliceAt K (cubeCorner b)) (fiberOmissions A b) (D b))
    (hpz : (p,z) ∈ K) :
    ∃ uv ∈ pairedList A D, (∃ s : ℝ, 0 < s ∧ p + s • uv.1 ∈ interior (unitCube n)) ∧
      Illuminates (sliceAt K p) uv.2 z := by
  have hp := (ho hpz).1
  have hs := slice_family hK ho (he p hp)
  have hf := face_body (k := 1) le_rfl (by omega) hs
  suffices h : ∃ b, trialAgrees b p ∧ ∃ v ∉ fiberOmissions A b,
      Illuminates (sliceAt K p) (D b v) z by
    obtain ⟨b,hb,v,hv,hl⟩ := h
    exact ⟨_,paired_member D hv,(open_base hp hb).1,hl⟩
  by_cases hb : ∃ b : Word n, p = cubeCorner b
  · obtain ⟨b,rfl⟩ := hb
    refine ⟨b,fun i => ?_,(hD b).2 z hpz⟩
    cases h : b i <;> simp [cubeCorner,h]
  push Not at hb
  by_cases hu : ∀ v u, hasPreference (sliceAt K p) z v → hasPreference (sliceAt K p) z u → v = u
  · exact paired_single hm hi hD hb hf hs.2.2.1 (he p hp) hpz hu
  push Not at hu
  obtain ⟨v,u,hv,hu,hne⟩ := hu
  obtain ⟨i,_,_,_,hpin⟩ := open_two hs.2.2.1 (he p hp) (ho hpz).2 hv hu hne
  obtain ⟨b,hb⟩ := agrees_exists p
  obtain ⟨t,ht,ht',q,hq,heq⟩ := (open_base hp hb).2
  obtain ⟨x,hx,hx1,hx2⟩ := he _ (cubeCorner_mem_unitCube b) v i
  obtain ⟨w,hw,hill⟩ := (hD b).2 x hx
  exact ⟨b,hb,w,hw,serves_light hf hpz hill.1
    (open_transfer hK ht ht' heq ⟨hx1,hx2⟩ hx (he q hq) hpin hill)⟩

theorem paired_lists (hm : 3 ≤ m) (hK : IsConvexBody K)
    (ho : K ⊆ unitCube n ×ˢ unitCube m)
    (he : ∀ b : Word n, meetsOpenEdges (sliceAt K (cubeCorner b)))
    (ha : ∀ x ∈ A, (cubeCorner x.1,cubeCorner x.2) ∉ K) (hi : productIndependent A)
    (hn : ∀ b v, (b,v) ∉ A → hasNeighbor (fiberOmissions A b) v) :
    ∃ D : Word n → Word m → Euc m,
      ∀ b, positiveList (sliceAt K (cubeCorner b)) (fiberOmissions A b) (D b) := by
  have h (b : Word n) : ∃ D, positiveList (sliceAt K (cubeCorner b)) (fiberOmissions A b) D := by
    have hh := slice_family hK ho (he b)
    refine open_fiber_list hm hh.1 hh.2.1 hh.2.2.1 (he b) ?_ (hi.1 b) ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha (b,v) (Finset.mem_filter.mp hv).2⟩
    intro v hv
    exact hn b v (fun h' => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))
  choose D hD using h
  exact ⟨D,hD⟩

end NearCube
