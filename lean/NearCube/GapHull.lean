-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GapAffine
public import NearCube.CornerHull
public import NearCube.PrismCorners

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

theorem gap_inner (ht : 0 < T) (hu : T ≤ 1/3) (hc : IsCompact F) (hf : Convex ℝ F)
    (hs : ¬(farWords F T).Nonempty) : box 0 (2/3) ⊆ F := by
  have hh (w) : ∃ x ∈ F, ∀ i, |x i - signedVertex w i| < T := by
    by_contra! h
    exact hs ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨x,hx,_⟩ := hh (fun _ => false)
  apply box_of_corners (by norm_num) hc hf ⟨x,hx⟩
  intro w
  obtain ⟨y,hy,he⟩ := hh w
  refine ⟨y,hy,fun i => ?_⟩
  have hh' := abs_lt.mp (he i)
  cases h : w i <;> norm_num [signedVertex,h] at hh' ⊢ <;> linarith

theorem gap_contain (e : Euc n ≃ᵃ[ℝ] Euc n) (hk : Convex ℝ K)
    (h : ∀ b, F ⊆ sliceAt K (e (cubeCorner b))) :
    (e '' unitCube n) ×ˢ F ⊆ K := by
  rintro ⟨p,z⟩ ⟨⟨u,hu,hp⟩,hz⟩
  change e u = p at hp
  subst p
  have hs : unitCube n ⊆ {q | (q,z) ∈ straightenBase e K} := by
    apply cube_contained _ (fun b => (in_straight e).mpr (h b hz))
    intro a ha b hb t s ht hs he
    have hc : Convex ℝ (straightenBase e K) := hk.affine_image (e.symm.prodCongr (AffineEquiv.refl ℝ (Euc m))).toAffineMap
    have hh := hc (show (a,z) ∈ straightenBase e K from ha)
      (show (b,z) ∈ straightenBase e K from hb) ht hs he
    change (t • a + s • b,t • z + s • z) ∈ straightenBase e K at hh
    rw [← add_smul,he,one_smul] at hh
    exact hh
  exact (in_straight e).mp (hs hu)

theorem gap_inner_product (ht : 0 < T) (hu : T ≤ 1/3)
    (e : Euc n ≃ᵃ[ℝ] Euc n) (hk : IsConvexBody K)
    (h : (farBases e K T).card = 0) :
    (e '' unitCube n) ×ˢ box 0 (2/3) ⊆ K := by
  apply gap_contain e hk.convex
  intro b
  apply gap_inner ht hu (gap_slice_compact hk _) (gap_slice_convex hk.convex _)
  intro he
  have h1 : b ∈ farBases e K T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  simp [Finset.card_eq_zero.mp h] at h1

end NearCube
