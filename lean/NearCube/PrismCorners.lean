-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingAffine

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n k : ℕ} {B G : Set (Euc n)} {K : Set (Euc n × Euc m)}
  {p u : Euc n} {z : Euc m} {D : Finset (Word m)} {A : Finset (Word n × Word m)}
  {Z : Set (Euc m)} {d : Word m → Euc m}

theorem cube_contained {F : Set (Euc m)} (h : Convex ℝ F)
    (hc : ∀ v, cubeCorner v ∈ F) : unitCube m ⊆ F := by
  rw [← (unitCube_isPolytope m).convexHull_extremePoints]
  apply convexHull_min _ h
  rw [unitCube_extremePoints_eq]
  rintro _ ⟨w,rfl⟩
  exact hc w

theorem all_corners_product (h : Convex ℝ K)
    (hc : ∀ b v, (cubeCorner b,cubeCorner v) ∈ K) :
    unitCube n ×ˢ unitCube m ⊆ K := by
  have hv (b : Word n) : unitCube m ⊆ sliceAt K (cubeCorner b) := by
    apply cube_contained _ (hc b)
    intro x hx y hy a c ha hc' hac
    have ht := h (show (cubeCorner b,x) ∈ K from hx) (show (cubeCorner b,y) ∈ K from hy) ha hc' hac
    change (a • cubeCorner b + c • cubeCorner b, a • x + c • y) ∈ K at ht
    rw [← add_smul,hac,one_smul] at ht
    exact ht
  rintro ⟨p,z⟩ ⟨hp,hz⟩
  suffices h : unitCube n ⊆ {q | (q,z) ∈ K} from h hp
  refine cube_contained ?_ (fun b => hv b hz)
  intro x hx y hy a c ha hc' hac
  have ht := h (show (x,z) ∈ K from hx) (show (y,z) ∈ K from hy) ha hc' hac
  change (a • x + c • y,a • z + c • z) ∈ K at ht
  rw [← add_smul,hac,one_smul] at ht
  exact ht

theorem proper_corner (e : Euc n ≃ᵃ[ℝ] Euc n) (h : faceHyp k (e '' unitCube n) K)
    (hne : K ≠ (e '' unitCube n) ×ˢ unitCube m) :
    ∃ b v, (e (cubeCorner b),cubeCorner v) ∉ K := by
  by_contra! hc
  have hs := all_corners_product (straight_properties e h).1.convex
    (fun b v => (in_straight e).mpr (hc b v))
  apply hne
  refine Subset.antisymm h.2.2.1 ?_
  rintro ⟨p,z⟩ ⟨⟨q,hq,he⟩,hz⟩
  change e q = p at he
  subst p
  exact (in_straight e).mp (hs ⟨hq,hz⟩)

theorem face_straight (e : Euc n ≃ᵃ[ℝ] Euc n) (h : faceHyp k (e '' unitCube n) K)
    (hk : 1 ≤ k) (hm : 2*k < m) : faceHyp k (unitCube n) (straightenBase e K) := by
  obtain ⟨hb,ho,hf,_⟩ := straight_properties e h
  refine ⟨(witness_unitCube_isConvexBody n).1,hb,ho,?_,fun p hp => hf p hp.1⟩
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (ho hx).1
  intro hp
  exact ⟨(p,mid m),core_region hk hm (hf p hp) (mid_mem hm),rfl⟩

end NearCube
