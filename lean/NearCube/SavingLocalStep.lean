-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n k : ℕ} {B G : Set (Euc n)} {K : Set (Euc n × Euc m)}
  {p u : Euc n} {z : Euc m} {D : Finset (Word m)} {A : Finset (Word n × Word m)}
  {Z : Set (Euc m)} {d : Word m → Euc m}

theorem group_step (hB : IsConvexBody B) (hg : G ⊆ B) (hc : IsCompact G)
    (hl : ∀ p ∈ G, Illuminates B u p) :
    ∃ v, ∀ p ∈ G, p + v ∈ interior B := by
  let T := {t : ℝ // 0 < t}
  let W (t : T) := {p : Euc n | p + t.val • u ∈ interior B}
  have ho (t : T) : IsOpen (W t) := isOpen_interior.preimage (by fun_prop)
  have hcov : G ⊆ ⋃ t : T, W t := by
    intro p hp
    obtain ⟨_,t,ht,hi⟩ := hl p hp
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,hi⟩
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover W ho hcov
  by_cases h : G.Nonempty
  case neg => exact ⟨0,fun p hp => (h ⟨p,hp⟩).elim⟩
  obtain ⟨p,hp⟩ := h
  obtain ⟨t,ht⟩ := mem_iUnion.mp (hS hp)
  obtain ⟨ht',_⟩ := mem_iUnion.mp ht
  obtain ⟨s,hs,hmin⟩ := S.exists_min_image (fun q : T => q.val) ⟨t,ht'⟩
  refine ⟨s.val • u,?_⟩
  intro p hp
  obtain ⟨q,hq⟩ := mem_iUnion.mp (hS hp)
  obtain ⟨hq',hi⟩ := mem_iUnion.mp hq
  exact Illuminates.mono hB.convex (hg hp) q.property hi s.property (hmin q hq')

theorem saved_uniform_step (hk : 1 ≤ k) (hm : 2*k < m) (hc : IsCompact Z)
    (hs : savingsList k D Z d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F ∈ faceFamily m k, ∀ z ∈ F, z ∈ Z →
      ∃ w ∉ D, ∃ t : ℝ, 0 < t ∧ ε*t < 1 ∧
        ∃ y ∈ F, (1-ε*t) • y + (ε*t) • mid m = z + t • d w := by
  haveI := profile_compact m k
  have hmem : mid m ∈ interior (⋂ p : Profile m k, hull p) := by
    refine mem_interior.mpr ⟨kernelRegion m k, ?_, region_open _ _, mid_mem hm⟩
    exact fun _ hx => mem_iInter.mpr fun p => core_region hk hm (profile_family p).1 hx
  have hopen := moving_hull_interior
    (fun p : Profile m k => (profile_family p).1.2.1) hmem hull_sections
  have hcont : Continuous (start (m := m) (k := k)) := continuous_subtypeVal.comp
    (continuous_apply none)
  let P := {p : Profile m k | start p ∈ Z}
  letI : CompactSpace ↥P := isCompact_iff_compactSpace.mp
    (hc.isClosed.preimage hcont).isCompact
  let V := Dᶜ.image d
  have hl (p : ↥P) : ∃ v ∈ V, Illuminates (hull p.val) v (start p.val) := by
    obtain ⟨hF,hz⟩ := profile_family p.val
    obtain ⟨H,t,x,y,hH,ht,ht',hx,hy,hz',hbin⟩ :=
      face_decomp (k := k) (by omega) hF.2.2.1 (fill_projection hF) hz
    obtain ⟨b,hb⟩ := nearest_exists hy
    obtain ⟨w,hw,hl⟩ := hs.2 _ hF _ hz H t x y hH ht ht' hx hy hz' hbin b hb (Or.inr p.property)
    exact ⟨_,Finset.mem_image_of_mem d (Finset.mem_compl.mpr hw),hl⟩
  have ho : IsOpen {a : ↥P × Euc m | a.2 ∈ interior (hull a.1.val)} :=
    hopen.preimage (show Continuous (fun a : ↥P × Euc m => (a.1.val,a.2)) by fun_prop)
  obtain ⟨ε,he,hstep⟩ := uniform_step (fun p : ↥P => hull p.val)
    (fun p => start p.val) (mid m) V (hcont.comp continuous_subtype_val) ho hl
  refine ⟨ε,he,?_⟩
  intro F hF z hz hZ
  obtain ⟨p,hp,hsub⟩ := profile_choice hF hz
  obtain ⟨v,hv,t,ht,het,y,hy,heq⟩ := hstep ⟨p,show start p ∈ Z by rwa [hp]⟩
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  exact ⟨w,Finset.mem_compl.mp hw,t,ht,het,y,hsub hy,by rw [← hp]; exact heq⟩

end NearCube
