-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingData
public import NearCube.OpenMain

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n k : ℕ} {B G : Set (Euc n)} {K : Set (Euc n × Euc m)}
  {p u : Euc n} {z : Euc m} {D : Finset (Word m)} {A : Finset (Word n × Word m)}
  {Z : Set (Euc m)} {d : Word m → Euc m}

theorem savings_pairs (hk : 1 ≤ k) (hm : 2*k < m)
    (hK : IsConvexBody K) (ho : K ⊆ unitCube n ×ˢ unitCube m)
    (hf : ∀ p ∈ unitCube n, sliceAt K p ∈ faceFamily m k)
    (ha : ∀ x ∈ A, (cubeCorner x.1,cubeCorner x.2) ∉ K)
    (hi : productIndependent A) (hs : ∀ b, saves k (fiberOmissions A b)) :
    illuminationNumber K + A.card ≤ 2^(n+m) := by
  have hsub : unitCube n ×ˢ kernelRegion m k ⊆ K :=
    fun x hx => core_region hk hm (hf x.1 hx.1) hx.2
  have hmid := mid_mem hm
  have hc (p) (hp : p ∈ interior (unitCube n)) : (p,mid m) ∈ interior K := by
    apply interior_mono hsub
    rw [interior_prod_eq,(region_open m k).interior_eq]
    exact ⟨hp,hmid⟩
  have hop := open_slice_region (c := mid m) hK.convex
    (fun p hp => hsub (show (p,mid m) ∈ unitCube n ×ˢ kernelRegion m k from ⟨hp,hmid⟩))
  have hex (b : Word n) : ∃ d, savingsList k (fiberOmissions A b) (sliceAt K (cubeCorner b)) d :=
    hs b _ (hf _ (cubeCorner_mem_unitCube b)).1 fun v hv => ha (b,v) (Finset.mem_filter.mp hv).2
  choose d hd using hex
  refine le_trans (Nat.add_le_add (open_product_step (L := pairedList A d) hK ho hop hc ?_)
    (le_refl _)) (paired_size A d)
  intro p z hpz
  have hp := (ho hpz).1
  have hF := hf p hp
  obtain ⟨H,t,x,y,hH,ht,ht',hx,hy,hz',hbin⟩ :=
    face_decomp (k := k) (by omega) hF.2.2.1 (fill_projection hF) (z := z) hpz
  obtain ⟨v,hv⟩ := nearest_exists hy
  obtain ⟨b,hb,huse⟩ : ∃ b, trialAgrees b p ∧
      (v ∉ fiberOmissions A b ∨ z ∈ sliceAt K (cubeCorner b)) := by
    by_cases hh : ∃ b : Word n, p = cubeCorner b
    · obtain ⟨b,rfl⟩ := hh
      refine ⟨b,fun i => ?_,Or.inr hpz⟩
      cases he : b i <;> simp [cubeCorner,he]
    push Not at hh
    obtain ⟨b,hb,hv⟩ := paired_label hi hh v
    exact ⟨b,hb,Or.inl hv⟩
  obtain ⟨w,hw,hl⟩ := (hd b).2 _ hF z hpz H t x y hH ht ht' hx hy hz' hbin v hv huse
  exact ⟨_,paired_member d hw,(open_base hp hb).1,hl⟩

theorem fiber_sum (A : Finset (Word n × Word m)) :
    (∑ b, (fiberOmissions A b).card) = A.card := by
  simp only [fiberOmissions,Finset.card_filter]
  rw [← Fintype.sum_prod_type' (fun b v => if (b,v) ∈ A then (1:ℕ) else 0)]
  simp

end NearCube
