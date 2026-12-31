-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)}
  {x z : Euc m} {v u : Word m} {i j : Fin m} {A : Finset (Word m)}

theorem edge_tube (hc : IsCompact F) {d : Euc m}
    (hl : ∀ z ∈ F, (∀ k, k ≠ i → z k = cubeCorner v k) → Illuminates F d z) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z ∈ F, (∀ k, k ≠ i → edgeGap v z k ≤ δ) →
      Illuminates F d z := by
  let S : Set (ℝ × Euc m) :=
    {a | Illuminates F d a.2} ∪ ⋃ k : Fin m, ⋃ _ : k ≠ i, {a | a.1 < edgeGap v a.2 k}
  have hopen : IsOpen S := by
    apply IsOpen.union ((isOpen_illuminated_points F d).preimage continuous_snd)
    refine isOpen_iUnion fun k => isOpen_iUnion fun _ =>
      isOpen_lt continuous_fst ?_
    unfold edgeGap
    fun_prop
  have hz : ({0} : Set ℝ) ×ˢ F ⊆ S := by
    rintro ⟨e,z⟩ ⟨he,hz⟩
    change e = 0 at he
    subst e
    by_cases ht : ∀ k, k ≠ i → z k = cubeCorner v k
    · exact Or.inl (hl z hz ht)
    push Not at ht
    obtain ⟨k,hk,hn⟩ := ht
    exact Or.inr (mem_iUnion.mpr ⟨k,mem_iUnion.mpr
      ⟨hk,abs_pos.mpr (sub_ne_zero.mpr hn)⟩⟩)
  obtain ⟨U,W,h1,h2,h3,h4,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton hc hopen hz
  have h0 : ({0} : Set ℝ) ⊆ U := by assumption
  have hU : IsOpen U := by assumption
  have hW : F ⊆ W := by assumption
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (h0 (mem_singleton 0)))] with δ hδ
  intro z hz hh
  rcases hsub (show (δ,z) ∈ U ×ˢ W from ⟨hδ,hW hz⟩) with h|h
  · exact h
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  obtain ⟨hne,hlt⟩ := mem_iUnion.mp hk
  exact ((hh k hne).not_gt hlt).elim

end NearCube
