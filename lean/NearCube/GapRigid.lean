-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GapFrame
public import NearCube.MainNear
public import NearCube.MeshData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem product_full (hm : 0 < m) (h : productParallelotope K) :
    illuminationNumber K = 2^(n+m) := by
  obtain ⟨f,rfl⟩ := h
  rw [illuminationNumber_affine_image,unitCube_illuminationNumber (by omega)]

theorem outer_product (e : Euc n ≃ᵃ[ℝ] Euc n) (m : ℕ) :
    productParallelotope ((e '' unitCube n) ×ˢ Q m) := by
  obtain ⟨f,hf,_⟩ := gap_frame e m
  obtain ⟨u,hu⟩ := outer_parallelotope (n+m)
  refine ⟨u.trans f,?_⟩
  change (f ∘ u) '' unitCube (n+m) = _
  rw [Set.image_comp,hu,hf]

theorem product_rigid (hm : 0 < m) (e : Euc n ≃ᵃ[ℝ] Euc n) (hk : IsConvexBody K)
    (hi : (e '' unitCube n) ×ˢ box 0 (2/3) ⊆ K)
    (ho : K ⊆ (e '' unitCube n) ×ˢ Q m)
    (he : illuminationNumber K = 2^(n+m)) : productParallelotope K := by
  obtain ⟨f,hf,hb⟩ := gap_frame e m
  have hi' : box 0 (2/3) ⊆ f.symm '' K :=
    fun x hx => ⟨f x,hi (hb (mem_image_of_mem f hx)),f.symm_apply_apply x⟩
  have ho' : f.symm '' K ⊆ Q (n+m) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := show x ∈ f '' Q (n+m) by rw [hf];exact ho hx
    rwa [f.symm_apply_apply]
  obtain ⟨u,hu⟩ := (centered (by omega : 1 ≤ n+m) (hk.affine_image f.symm) hi' ho').2.mp
    ((illuminationNumber_affine_image K f.symm).trans he)
  refine ⟨u.trans f,?_⟩
  change (f ∘ u) '' unitCube (n+m) = _
  rw [Set.image_comp,hu,← Set.image_comp]
  simp [Function.comp_def]

end NearCube
