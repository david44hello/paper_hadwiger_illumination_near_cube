-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingBase

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n k : ℕ} {B G : Set (Euc n)} {K : Set (Euc n × Euc m)}
  {p u : Euc n} {z : Euc m} {D : Finset (Word m)} {A : Finset (Word n × Word m)}
  {Z : Set (Euc m)} {d : Word m → Euc m}

/-- Express a parallelotope in its own affine coordinates. -/
def straightenBase (e : Euc n ≃ᵃ[ℝ] Euc n) (K : Set (Euc n × Euc m)) :=
  (e.symm.prodCongr (AffineEquiv.refl ℝ (Euc m))) '' K

theorem in_straight (e : Euc n ≃ᵃ[ℝ] Euc n) :
    (p,z) ∈ straightenBase e K ↔ (e p,z) ∈ K := by
  constructor
  · rintro ⟨⟨q,u⟩,hqu,hf⟩
    change (e.symm q,u) = (p,z) at hf
    rcases Prod.mk.inj hf with ⟨rfl,rfl⟩
    simpa using hqu
  intro hz
  exact ⟨(e p,z),hz,Prod.ext (e.symm_apply_apply p) rfl⟩

theorem straight_properties (e : Euc n ≃ᵃ[ℝ] Euc n) (h : faceHyp k (e '' unitCube n) K) :
    IsConvexBody (straightenBase e K) ∧ straightenBase e K ⊆ unitCube n ×ˢ unitCube m ∧
      (∀ p ∈ unitCube n, sliceAt (straightenBase e K) p ∈ faceFamily m k) ∧
      illuminationNumber K = illuminationNumber (straightenBase e K) := by
  refine ⟨h.2.1.affine_image _,?_,?_,(illuminationNumber_affine_image K _).symm⟩
  · rintro ⟨p,z⟩ hp
    have h' := h.2.2.1 ((in_straight e).mp hp)
    obtain ⟨u,hu,heu⟩ := h'.1
    exact ⟨e.injective heu ▸ hu,h'.2⟩
  intro p hp
  have heq : sliceAt (straightenBase e K) p = sliceAt K (e p) :=
    Set.ext fun z => in_straight e
  rw [heq]
  exact all_slices h _ (mem_image_of_mem e hp)

theorem saving_global (hk : 1 ≤ k) (hm : 2*k < m)
    (e : Euc n ≃ᵃ[ℝ] Euc n) (h : faceHyp k (e '' unitCube n) K)
    (ha : ∀ x ∈ A, (e (cubeCorner x.1),cubeCorner x.2) ∉ K)
    (hi : productIndependent A) (hs : ∀ b, saves k (fiberOmissions A b)) :
    illuminationNumber K + (∑ b, (fiberOmissions A b).card) ≤ 2^(n+m) := by
  obtain ⟨hb,ho,hf,he⟩ := straight_properties e h
  rw [fiber_sum,he]
  exact savings_pairs hk hm hb ho hf (fun x hx hh => ha x hx ((in_straight e).mp hh)) hi hs

end NearCube
