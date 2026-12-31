-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ClosedSaving

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n k : ℕ} {B G : Set (Euc n)} {K : Set (Euc n × Euc m)}
  {p u : Euc n} {z : Euc m} {D : Finset (Word m)} {A : Finset (Word n × Word m)}
  {Z : Set (Euc m)} {d : Word m → Euc m}

theorem closed_vertex (hm : 3 ≤ m) (h : faceHyp 1 B K) (hp : p ∈ B)
    {c : Word m} (hc : (p,cubeCorner c) ∉ K) :
    ∃ L : Finset (Euc n × Euc m), L.card < 2^m ∧
      ∀ z, (p,z) ∈ K → ∃ d ∈ L, Illuminates K d (p,z) := by
  have hF := all_slices h p hp
  obtain ⟨V,hV,h0,hill⟩ := closed_saving hm hF (c := c) hc
  let F := sliceAt K p
  letI : CompactSpace ↥F := isCompact_iff_compactSpace.mp hF.1
  have hO : IsOpen {a : ↥F × Euc m | a.2 ∈ interior F} := isOpen_interior.preimage continuous_snd
  obtain ⟨ε,he,hstep⟩ := uniform_step (fun _ : ↥F => F) Subtype.val (mid m) V
    continuous_subtypeVal hO (fun z => hill z.val z.property)
  have hsub : B ×ˢ kernelRegion m 1 ⊆ K :=
    fun x hx => core_region le_rfl (by omega) (all_slices h x.1 hx.1) hx.2
  obtain ⟨b,hb⟩ := h.1.2.2
  have hmid : (b,mid m) ∈ interior K := by
    apply interior_mono hsub
    rw [interior_prod_eq,(region_open m 1).interior_eq]
    exact ⟨hb,mid_mem (by omega)⟩
  let f : Euc m → Euc n × Euc m := fun w => (ε • (b-p),w)
  refine ⟨V.image f,Finset.card_image_le.trans_lt hV,?_⟩
  intro z hz
  obtain ⟨w,hw,t,ht,het,y,hy,heq⟩ := hstep ⟨z,hz⟩
  have hyK : (p,y) ∈ K := hy
  refine ⟨f w,Finset.mem_image_of_mem f hw,fun hf => h0 ?_,t,ht,?_⟩
  · have : w = 0 := congrArg Prod.snd hf
    rwa [← this]
  refine h.2.1.convex.openSegment_interior_closure_subset_interior
    hmid (subset_closure hyK) ⟨ε*t,1-ε*t,mul_pos he ht,sub_pos.mpr het,by ring,?_⟩
  apply Prod.ext
  · change (ε*t) • b + (1-ε*t) • p = p + t • (ε • (b-p))
    rw [smul_smul t ε,mul_comm t ε,smul_sub,sub_smul,one_smul]
    abel
  change (ε*t) • mid m + (1-ε*t) • y = z + t • w
  rw [add_comm]; exact heq

end NearCube
