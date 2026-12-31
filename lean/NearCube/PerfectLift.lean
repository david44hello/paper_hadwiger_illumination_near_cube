-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PerfectBound
public import NearCube.PerfectPaired

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n l : ℕ} {K : Set (Euc n × Euc m)} {F : Set (Euc m)}
  {p : Euc n} {z : Euc m} {b : Word n} {v u : Word m}
  {D : Word n → Finset (Euc m)} {χ : Word n → Bool}

def parityLimit (m : ℕ) (improved : Bool) (l : ℕ) : Prop :=
  ∀ (F : Set (Euc m)) (c : Bool), openBody F → colorClass m c ⊆ absent F →
    (improved = true → absent F ⊆ colorClass m c) → lightLimit F c l

theorem parity_box (hm : 3 ≤ m) {improved : Bool} (hu : parityLimit m improved l)
    (hK : IsConvexBody K) (ho : K ⊆ unitCube n ×ˢ unitCube m)
    (ha : alternatingParity χ)
    (he : ∀ b : Word n, let F := sliceAt K (cubeCorner b);
      meetsOpenEdges F ∧ colorClass m (χ b) ⊆ absent F ∧
        (improved = true → absent F ⊆ colorClass m (χ b))) :
    illuminationNumber K ≤ 2^n*l := by
  have hh := slice_open_edges hK.convex (fun b => (he b).1)
  have hsub : unitCube n ×ˢ kernelRegion m 1 ⊆ K :=
    fun x hx => core_region (k := 1) le_rfl (by omega) (slice_family hK ho (hh x.1 hx.1)) hx.2
  have hmid := mid_mem (k := 1) (m := m) (by omega)
  have hc (p) (hp : p ∈ interior (unitCube n)) : (p,mid m) ∈ interior K := by
    apply interior_mono hsub
    rw [interior_prod_eq,(region_open m 1).interior_eq]
    exact ⟨hp,hmid⟩
  have hop := open_slice_region (c := mid m) hK.convex
    (fun p hp => hsub (show (p,mid m) ∈ unitCube n ×ˢ kernelRegion m 1 from ⟨hp,hmid⟩))
  have hv (b) : lightLimit (sliceAt K (cubeCorner b)) (χ b) l := by
    have hs := slice_family hK ho (he b).1
    exact hu _ _ ⟨face_body (k := 1) le_rfl (by omega) hs,hs.2.2.1,(he b).1⟩
      (he b).2.1 (he b).2.2
  unfold lightLimit at hv
  choose D hD hcard using hv
  exact (open_product_step hK ho hop hc
    (fun _ _ => alternating_paired hm hK ho hh ha hD)).trans (light_pairs_card hcard)

theorem parity_lift (hm : 3 ≤ m) {improved : Bool} (hu : parityLimit m improved l)
    (e : Euc n ≃ᵃ[ℝ] Euc n) (h : alternatingFibers K e improved) :
    illuminationNumber K ≤ 2^n*l := by
  obtain ⟨hK,ho,χ,ha,he⟩ := h
  let f := e.symm.prodCongr (AffineEquiv.refl ℝ (Euc m))
  have hmem (p : Euc n) (z : Euc m) : (p,z) ∈ f '' K ↔ (e p,z) ∈ K := by
    constructor
    · rintro ⟨⟨q,u⟩,hqu,hf⟩
      change (e.symm q,u) = (p,z) at hf
      rcases Prod.mk.inj hf with ⟨rfl,rfl⟩
      simpa using hqu
    intro hz
    exact ⟨(e p,z),hz,Prod.ext (e.symm_apply_apply p) rfl⟩
  rw [← illuminationNumber_affine_image K f]
  refine parity_box hm hu (hK.affine_image f) ?_ ha ?_
  · rintro ⟨p,z⟩ h'
    have hx := ho ((hmem p z).mp h')
    obtain ⟨u,hu',heu⟩ := hx.1
    exact ⟨e.injective heu ▸ hu',hx.2⟩
  intro b
  have heq : sliceAt (f '' K) (cubeCorner b) = sliceAt K (e (cubeCorner b)) :=
    Set.ext fun z => hmem _ z
  dsimp only
  rw [heq]
  exact he b

end NearCube
