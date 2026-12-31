-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingLocalStep

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n k : ℕ} {B G : Set (Euc n)} {K : Set (Euc n × Euc m)}
  {p u : Euc n} {z : Euc m} {D : Finset (Word m)} {A : Finset (Word n × Word m)}
  {Z : Set (Euc m)} {d : Word m → Euc m}

theorem saving_local (hk : 1 ≤ k) (hm : 2*k < m) (h : faceHyp k B K)
    (hg : G ⊆ B) (hc : IsCompact G) (hl : ∀ p ∈ G, Illuminates B u p)
    (hs : saves k D) (ha : ∀ b ∈ D, ∀ p ∈ G, (p,cubeCorner b) ∉ K) :
    localSaving K G D := by
  let Z := Prod.snd '' (K ∩ Prod.fst ⁻¹' G)
  have hz : IsCompact Z :=
    (h.2.1.isCompact.inter_right (hc.isClosed.preimage continuous_fst)).image continuous_snd
  have hmiss (b) (hb : b ∈ D) : cubeCorner b ∉ Z := by
    rintro ⟨⟨p,z⟩,⟨hpz,hp⟩,he⟩
    change z = cubeCorner b at he
    exact ha b hb p hp (he ▸ hpz)
  obtain ⟨d,hd⟩ := hs Z hz hmiss
  obtain ⟨ε,he,hstep⟩ := saved_uniform_step hk hm hz hd
  obtain ⟨a,ha'⟩ := group_step h.1 hg hc hl
  let f : Word m → Euc n × Euc m := fun w => (ε • a,d w)
  refine ⟨Dᶜ.image f,?_,?_⟩
  · refine (Nat.add_le_add Finset.card_image_le (le_refl _)).trans_eq ?_
    rw [Finset.card_compl_add_card]
    simp [Word]
  rintro ⟨p,z⟩ ⟨hbd,hp⟩
  have hpz := h.2.1.frontier_subset hbd
  have hz' : z ∈ Z := ⟨(p,z),⟨hpz,hp⟩,rfl⟩
  obtain ⟨w,hw,t,ht,het,y,hy,hyz⟩ := hstep _ (all_slices h p (hg hp)) z hpz hz'
  have hprod : B ×ˢ kernelRegion m k ⊆ K :=
    fun p hp => core_region hk hm (all_slices h p.1 hp.1) hp.2
  have hmid : (p+a,mid m) ∈ interior K := by
    apply interior_mono hprod
    rw [interior_prod_eq, (region_open m k).interior_eq]
    exact ⟨ha' p hp,mid_mem hm⟩
  refine ⟨f w,Finset.mem_image_of_mem f (Finset.mem_compl.mpr hw),
    fun hf => hd.1 w hw (congrArg Prod.snd hf),t,ht,?_⟩
  have hyK : (p,y) ∈ K := hy
  refine h.2.1.convex.openSegment_interior_closure_subset_interior
    hmid (subset_closure hyK) ⟨ε*t,1-ε*t,mul_pos he ht,sub_pos.mpr het,by ring,?_⟩
  apply Prod.ext
  · change (ε*t) • (p+a) + (1-ε*t) • p = p + t • (ε • a)
    rw [smul_smul t ε, mul_comm t ε,smul_add, sub_smul, one_smul]
    abel
  change (ε*t) • mid m + (1-ε*t) • y = z + t • d w
  rw [add_comm,hyz]

end NearCube
