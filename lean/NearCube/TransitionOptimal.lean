-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionMax

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem leaf_charge (h : CenterChoice S B c m) {J : Finset (Fin n)}
    (hmiss : ∀ j ∈ J, flipAt c j ∈ S) (hfree : ∀ j ∈ J, flipAt c j ∉ B) :
    J.card ≤ ((B \ flipSet c).filter fun v => hammingDist v c ≤ 2).card := by
  let X := J.image (flipAt c)
  let Y := (B \ flipSet c).filter fun v => hammingDist v c ≤ 2
  have hx : X ⊆ S := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact hmiss j hj
  have hl : X ⊆ flipSet c := Finset.image_subset_image (Finset.subset_univ _)
  have hd : Disjoint X B := by
    apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact hfree j hj
  have hy : Y ⊆ B := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hb (x) (hx : x ∈ X) (i) (hi : flipAt x i ∈ B) : flipAt x i ∈ Y := by
    have ht := hammingDist_triangle (flipAt x i) x c
    rw [hammingDist_comm (flipAt x i) x,hamming_flip,flip_exact_one.mp (hl hx)] at ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨hi,independent_flip (flip_center_sep c) (hl hx) i⟩,ht⟩
  obtain ⟨D,hD,hsep,he,_⟩ := layer_swap h.sub h.sep hx (sub_sep (flip_center_sep c) hl) hd hy hb c
  have hu := sep_max_le hD hsep
  rw [← h.full] at hu
  have hh : X.card = J.card := Finset.card_image_of_injective _ (flip_bit_inj c)
  change _ ≤ Y.card
  omega

theorem optimal_charge (h : CenterChoice S B c m) (hc : crowded S k m)
    (hn : 2*m+2 ≤ n) (hk : k < n) (he : B.card = k+1)
    (hs : A ⊆ S) (ha : separated 2 A) (hd : Disjoint A B)
    (hu : ∀ x ∈ A, x ∉ flipSet c) (hl : w ∈ B) (hw : w ∈ flipSet c)
    (hy : Y ⊆ B \ flipSet c) (hb : ∀ x ∈ A, ∀ i, flipAt x i ∈ B →
      flipAt x i = w ∨ flipAt x i ∈ Y) : A.card ≤ Y.card := by
  have hy' : insert w Y ⊆ B := Finset.insert_subset hl (hy.trans Finset.sdiff_subset)
  obtain ⟨D,hD,hsep,hsize,hnon⟩ := layer_swap h.sub h.sep hs ha hd hy'
    (fun x hx i hi => Finset.mem_insert.mpr (hb x hx i hi)) c
  have hne : w ∉ Y := fun hv => (Finset.mem_sdiff.mp (hy hv)).2 hw
  rw [Finset.card_insert_of_notMem hne] at hsize
  have hY : insert w Y \ flipSet c = Y := by
    ext v
    rw [Finset.mem_sdiff,Finset.mem_insert]
    exact ⟨fun h => h.1.resolve_left (by rintro rfl; exact h.2 hw),
      fun hv => ⟨Or.inr hv,(Finset.mem_sdiff.mp (hy hv)).2⟩⟩
  have hA : A \ flipSet c = A := by
    ext v
    exact Finset.mem_sdiff.trans ⟨And.left,fun hv => ⟨hv,hu _ hv⟩⟩
  rw [hY,hA] at hnon
  have hle := sep_max_le hD hsep
  rw [← h.full] at hle
  have hm := h.small
  by_contra! hgt
  have hsmall := crowded_gap (c := c) hc hD hsep (by omega) hk hn (by omega)
  have := h.optimal D hD hsep (by omega) hsmall
  omega

end NearCube
