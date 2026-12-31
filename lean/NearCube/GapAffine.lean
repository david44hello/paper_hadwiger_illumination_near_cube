-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GapProduct
public import NearCube.SavingAffine

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

variable {g : GapData α} {χ : Word n → Bool} {P : Word n → GridCenters m}
  {b : Word n} {U : Set (Euc m)}

theorem gap_affine (hg : GapReady g m) (ht : 0 < T) (hu : T ≤ g.ε/4)
    (e : Euc n ≃ᵃ[ℝ] Euc n) (hk : IsConvexBody K)
    (hi : (e '' unitCube n) ×ˢ scaledCore m α (T/20) ⊆ K)
    (ho : K ⊆ (e '' unitCube n) ×ˢ Q m) :
    illuminationNumber K + ((farBases e K T).card+1)/2 ≤ 2^(n+m) := by
  have he : farBases (AffineEquiv.refl ℝ (Euc n)) (straightenBase e K) T = farBases e K T := by
    have hh (p : Euc n) : sliceAt (straightenBase e K) p = sliceAt K (e p) :=
      Set.ext fun z => in_straight e
    simp only [farBases,AffineEquiv.refl_apply,hh]
  rw [← he,← illuminationNumber_affine_image K (e.symm.prodCongr (AffineEquiv.refl ℝ (Euc m)))]
  apply gap_product hg ht hu (hk.affine_image _)
  · rintro ⟨p,z⟩ ⟨hp,hz⟩
    exact (in_straight e).mpr (hi ⟨mem_image_of_mem e hp,hz⟩)
  rintro ⟨p,z⟩ hp
  have h := ho ((in_straight e).mp hp)
  obtain ⟨u,hu,he⟩ := h.1
  exact ⟨e.injective he ▸ hu,h.2⟩

theorem gap_slice_compact (hk : IsConvexBody K) (p : Euc n) : IsCompact (sliceAt K p) := by
  have he : sliceAt K p = Prod.snd '' (K ∩ Prod.fst ⁻¹' {p}) := by
    ext x
    constructor
    · exact fun hx => ⟨(p,x),⟨hx,rfl⟩,rfl⟩
    rintro ⟨⟨q,y⟩,⟨h,hq⟩,rfl⟩
    change q = p at hq
    subst q;exact h
  rw [he]
  exact (hk.isCompact.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd

theorem gap_slice_convex (hk : Convex ℝ K) (p : Euc n) : Convex ℝ (sliceAt K p) := by
  intro x hx y hy a b ha hb hab
  have h := hk (show (p,x) ∈ K from hx) (show (p,y) ∈ K from hy) ha hb hab
  change (a • p + b • p, a • x + b • y) ∈ K at h
  rw [← add_smul,hab,one_smul] at h
  exact h

end NearCube
