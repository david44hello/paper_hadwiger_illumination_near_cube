-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.VertexCoordinates
public import NearCube.Intrinsic

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {P K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}

theorem vertex_missing (h : coordinatesOn G P) (w : Word n) :
    vertexCoordinates h w ∈ outsideVertices P K ↔ w ∈ absent (G '' K) :=
  (coordinates_absent G w).symm

theorem outside_count (h : coordinatesOn G P) :
    (outsideVertices P K).ncard = (absent (G '' K)).card := by
  have he : outsideVertices P K = vertexCoordinates h '' (↑(absent (G '' K)) : Set (Word n)) := by
    ext x
    obtain ⟨w,rfl⟩ := (vertexCoordinates h).surjective x
    rw [(vertexCoordinates h).injective.mem_set_image]
    exact vertex_missing h w
  rw [he,Set.ncard_image_of_injective _ (vertexCoordinates h).injective,Set.ncard_coe_finset]

theorem outside_independence (h : coordinatesOn G P) :
    indepNumberOn (polytopeGraph P) (outsideVertices P K) =
      maxSeparated 2 (absent (G '' K)) := by
  let C := vertexCoordinates h
  let B := absent (G '' K)
  let Y := {k : ℕ | ∃ I : Finset (vertSet P), (I : Set (vertSet P)) ⊆ outsideVertices P K ∧
    (∀ u ∈ I, ∀ v ∈ I, ¬ (polytopeGraph P).Adj u v) ∧ I.card = k}
  have hub : ∀ k ∈ Y, k ≤ maxSeparated 2 B := by
    rintro _ ⟨I,hI,hs,rfl⟩
    let T := I.image C.symm
    have ht : T ⊆ B := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      apply (vertex_missing h _).mp
      change C (C.symm v) ∈ outsideVertices P K
      rw [C.apply_symm_apply]
      exact hI hv
    have hm (v) (hv : v ∈ T) : C v ∈ I := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      rwa [C.apply_symm_apply]
    have hsep : separated 2 T := by
      intro u hu v hv hne
      have h1 : hammingDist u v ≠ 1 := fun he =>
        hs _ (hm u hu) _ (hm v hv) ((vertex_adj h u v).mpr he)
      have h0 : 0 < hammingDist u v := by
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
        exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      omega
    have hc : T.card = I.card := Finset.card_image_of_injective _ C.symm.injective
    rw [← hc]
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,hsep⟩)
  change sSup Y = maxSeparated 2 B
  have hne : Y.Nonempty := ⟨0,∅,by simp,by simp,rfl⟩
  refine le_antisymm (csSup_le hne hub) ?_
  apply Finset.sup_le
  intro T ht
  obtain ⟨ht,hs⟩ := Finset.mem_filter.mp ht
  have hsub := Finset.mem_powerset.mp ht
  apply le_csSup (show BddAbove Y from ⟨_,fun _ => hub _⟩)
  refine ⟨T.image C,?_,?_,Finset.card_image_of_injective _ C.injective⟩
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact (vertex_missing h _).mpr (hsub hv)
  · intro u hu v hv he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    have hn : a ≠ b := by rintro rfl; exact he.ne rfl
    have hd := hs a ha b hb hn
    rw [(vertex_adj h a b).mp he] at hd
    omega

/-- Intrinsic graph form of the vertex estimate, independent of any labelling. -/
theorem intrinsic_graph : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K →
    centerNear K → (deficit K:ℝ) ≤ (2:ℝ)^((605/1000:ℝ)*n) →
    ∃ P : Set (Euc n), uniqueContainer K P ∧
      deficit K ≤ (outsideVertices P K).ncard ∧
      (outsideVertices P K).ncard ≤ 2 * indepNumberOn (polytopeGraph P) (outsideVertices P K) ∧
      2 * indepNumberOn (polytopeGraph P) (outsideVertices P K) ≤ 8 * deficit K ∧
      ∀ H : Euc n ≃ᵃ[ℝ] Euc n, H '' K = K → H '' P = P := by
  filter_upwards [intrinsic] with n hi
  intro K hb hn hd
  obtain ⟨P,G,hP,hG,hh⟩ := hi K hb hn hd
  refine ⟨P,hP,?_⟩
  rwa [outside_count hG,outside_independence hG]

end NearCube
