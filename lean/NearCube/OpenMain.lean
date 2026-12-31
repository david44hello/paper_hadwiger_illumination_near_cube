-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenPaired
public import NearCube.OpenProduct

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n : ℕ} {K : Set (Euc n × Euc m)} {A : Finset (Word n × Word m)}
  {p : Euc n} {z : Euc m} {b : Word n} {v u : Word m}
  {D : Word n → Word m → Euc m}

theorem open_box (hm : 3 ≤ m) (hK : IsConvexBody K)
    (ho : K ⊆ unitCube n ×ˢ unitCube m)
    (he : ∀ b : Word n, meetsOpenEdges (sliceAt K (cubeCorner b)))
    (ha : ∀ x ∈ A, (cubeCorner x.1,cubeCorner x.2) ∉ K) (hi : productIndependent A)
    (hn : ∀ b v, (b,v) ∉ A → hasNeighbor (fiberOmissions A b) v) :
    illuminationNumber K + A.card ≤ 2^(n+m) := by
  have hh := slice_open_edges hK.convex he
  have hsub : unitCube n ×ˢ kernelRegion m 1 ⊆ K :=
    fun x hx => core_region (k := 1) le_rfl (by omega)
      (slice_family hK ho (hh x.1 hx.1)) hx.2
  have hmid := mid_mem (k := 1) (m := m) (by omega)
  have hc (p) (hp : p ∈ interior (unitCube n)) : (p,mid m) ∈ interior K := by
    apply interior_mono hsub
    rw [interior_prod_eq,(region_open m 1).interior_eq]
    exact ⟨hp,hmid⟩
  have hop := open_slice_region (c := mid m) hK.convex
    (fun p hp => hsub (show (p,mid m) ∈ unitCube n ×ˢ kernelRegion m 1 from ⟨hp,hmid⟩))
  obtain ⟨D,hD⟩ := paired_lists hm hK ho he ha hi hn
  exact (Nat.add_le_add (open_product_step hK ho hop hc
    (fun _ _ => paired_lit hm hK ho hh hi hD)) (le_refl _)).trans (paired_size A D)

/-- Theorem 23.1. The base is expressed in its affine cube coordinates.
The base dimension is unrestricted, including zero. -/
theorem open_lift (hm : 3 ≤ m) (e : Euc n ≃ᵃ[ℝ] Euc n) (hK : IsConvexBody K)
    (ho : K ⊆ (e '' unitCube n) ×ˢ unitCube m)
    (he : ∀ b : Word n, meetsOpenEdges (sliceAt K (e (cubeCorner b))))
    (ha : ∀ x ∈ A, (e (cubeCorner x.1),cubeCorner x.2) ∉ K) (hi : productIndependent A)
    (hn : ∀ b v, (b,v) ∉ A → hasNeighbor (fiberOmissions A b) v) :
    illuminationNumber K + A.card ≤ 2^(n+m) := by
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
  refine open_box (A := A) hm (hK.affine_image f) ?_ ?_ ?_ hi hn
  · rintro ⟨p,z⟩ h
    have h' := ho ((hmem p z).mp h)
    obtain ⟨u,hu,heu⟩ := h'.1
    exact ⟨e.injective heu ▸ hu,h'.2⟩
  · intro b
    have heq : sliceAt (f '' K) (cubeCorner b) = sliceAt K (e (cubeCorner b)) :=
      Set.ext fun z => hmem _ z
    rw [heq]
    exact he b
  exact fun x hx h => ha x hx ((hmem _ _).mp h)

end NearCube
