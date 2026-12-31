-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Tube
public import NearCube.ProductStep

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)}
  {x z : Euc m} {v u : Word m} {i j : Fin m} {A : Finset (Word m)}

theorem open_product_step {Z : Set (Euc m)} (hK : IsConvexBody K)
    (hsub : K ⊆ unitCube n ×ˢ Z)
    (ho : IsOpen {a : ↥(unitCube n) × Euc m | a.2 ∈ interior (sliceAt K a.1.val)})
    {c : Euc m} (hc : ∀ p ∈ interior (unitCube n), (p,c) ∈ interior K)
    {L : Finset (Euc n × Euc m)}
    (hl : ∀ p z, (p,z) ∈ K → ∃ uv ∈ L, (∃ s : ℝ, 0 < s ∧
      p + s • uv.1 ∈ interior (unitCube n)) ∧ Illuminates (sliceAt K p) uv.2 z) :
    illuminationNumber K ≤ L.card := by
  let P := ↥K
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hK.isCompact
  let b : P → ↥(unitCube n) := fun p => ⟨p.val.1,(hsub p.property).1⟩
  let z : P → Euc m := fun p => p.val.2
  have hb : Continuous b := (continuous_fst.comp continuous_subtypeVal).subtype_mk _
  have hz : Continuous z := continuous_snd.comp continuous_subtypeVal
  let S : Set (ℝ × P) := {r | ∃ uv ∈ L, uv.2 ≠ 0 ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
    (b r.2).val + s • uv.1 ∈ interior (unitCube n) ∧ r.1*t/s < 1 ∧
    ∃ y ∈ sliceAt K (b r.2).val, (1-r.1*t/s) • y + (r.1*t/s) • c = z r.2 + t • uv.2}
  have hlocal (p : P) : ((0:ℝ),p) ∈ interior S := by
    obtain ⟨uv,huv,⟨s,hs,hs'⟩,hne,t,ht,ht'⟩ := hl _ _ p.property
    let a := fun r : ℝ × P => r.1*t/s
    let y := fun r : ℝ × P => (1-a r)⁻¹ • (z r.2 + t • uv.2 - a r • c)
    have ha : Continuous a := by unfold a; fun_prop
    have ha0 : a (0,p) = 0 := by simp [a]
    have hy : ContinuousAt y (0,p) := by
      unfold y
      fun_prop (disch := simp [ha0])
    have hg : ContinuousAt (fun r : ℝ × P => (b r.2,y r)) (0,p) :=
      (hb.comp continuous_snd).continuousAt.prodMk hy
    have hnear : ∀ᶠ r in 𝓝 ((0:ℝ),p), y r ∈ interior (sliceAt K (b r.2).val) := by
      refine hg.preimage_mem_nhds (ho.mem_nhds ?_)
      change y (0,p) ∈ interior (sliceAt K (b p).val)
      simpa [y,ha0,b,z] using ht'
    have hnear' : ∀ᶠ r in 𝓝 ((0:ℝ),p), (b r.2).val + s • uv.1 ∈ interior (unitCube n) :=
      (isOpen_interior.preimage
        (show Continuous (fun r : ℝ × P => (b r.2).val + s • uv.1) by fun_prop)).mem_nhds hs'
    have hlt : ∀ᶠ r in 𝓝 ((0:ℝ),p), a r < 1 :=
      (isOpen_lt ha continuous_const).mem_nhds (show a (0,p) < 1 by simp [ha0])
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hnear,hnear',hlt] with r hr hr' hlt
    refine ⟨uv,huv,hne,s,t,hs,ht,hr',hlt,y r,interior_subset hr,?_⟩
    change (1-a r) • y r + a r • c = z r.2 + t • uv.2
    unfold y
    rw [smul_inv_smul₀ (sub_pos.mpr hlt).ne',sub_add_cancel]
  have hzero : ({0} : Set ℝ) ×ˢ (univ : Set P) ⊆ interior S := by
    rintro ⟨e,p⟩ ⟨he,_⟩
    change e = 0 at he
    subst e
    exact hlocal p
  obtain ⟨U,W,h₁,h₂,h₃,h₄,huw⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hzero
  have h0 : ({0} : Set ℝ) ⊆ U := by assumption
  have hU : IsOpen U := by assumption
  have hW : (univ : Set P) ⊆ W := by assumption
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ U :=
    mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (h0 (mem_singleton 0)))
  obtain ⟨ε,hε,hε'⟩ := (hev.and (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin)).exists
  let f : Euc n × Euc m → Euc n × Euc m := fun uv => (ε • uv.1,uv.2)
  suffices h : IlluminatesSet K (L.image f) (frontier K) from
    (minLights_le_of_illuminatesSet h).trans Finset.card_image_le
  rintro ⟨p,u⟩ hu
  let r : P := ⟨(p,u),hK.frontier_subset hu⟩
  have hh : (ε,r) ∈ S := interior_subset (huw ⟨hε,hW (mem_univ r)⟩)
  obtain ⟨uv,huv,hne,s,t,hs,ht,hi,hlt,y,hy,heq⟩ := hh
  change ε*t/s < 1 at hlt
  change p + s • uv.1 ∈ interior (unitCube n) at hi
  change (p,y) ∈ K at hy
  change (1-ε*t/s) • y + (ε*t/s) • c = u + t • uv.2 at heq
  refine ⟨f uv,Finset.mem_image_of_mem f huv,fun h => hne (congrArg Prod.snd h),
    t,ht,hK.convex.openSegment_interior_closure_subset_interior (hc _ hi) (subset_closure hy) ?_⟩
  refine ⟨ε*t/s,1-ε*t/s,by positivity,sub_pos.mpr hlt,by ring,?_⟩
  apply Prod.ext
  · change (ε*t/s) • (p + s • uv.1) + (1-ε*t/s) • p = p + t • (ε • uv.1)
    rw [smul_add,smul_smul,div_mul_cancel₀ _ hs.ne',smul_smul,mul_comm t ε,sub_smul,one_smul]
    abel
  · change (ε*t/s) • c + (1-ε*t/s) • y = u + t • uv.2
    rw [add_comm,heq]

end NearCube
