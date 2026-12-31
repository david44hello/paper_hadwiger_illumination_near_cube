-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatGeneral

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

theorem cut_disjoint (hm : 1 ≤ m) (hs : separated 2 S)
    (hv : v ∈ cutBad S r) : v ∉ S := by
  intro hv'
  exact independent_flip hs hv' ⟨0,hm⟩ ((Finset.mem_filter.mp hv).2.1 _)

theorem missing_charges (ht : oneNeighbor T) (hs : ∀ v ∈ T, ∀ i, flipAt v i ∈ S)
    (A : Finset (Word m)) :
    (T.filter (hasNeighbor A)).card ≤ (S \ A).card := by
  let U := T.filter (hasNeighbor A)
  have h (v) (hv : v ∈ U) : ∃ i, flipAt v i ∉ A := (Finset.mem_filter.mp hv).2
  have hne : ∀ v ∈ U, ∃ w ∈ S \ A, ∃ i, w = flipAt v i := by
    intro v hv
    obtain ⟨i,hi⟩ := h v hv
    exact ⟨_,Finset.mem_sdiff.mpr ⟨hs v (Finset.mem_filter.mp hv).1 i,hi⟩,i,rfl⟩
  choose! f hf hg using hne
  apply Finset.card_le_card_of_injOn f hf
  intro v hv w hw he
  obtain ⟨i,hi⟩ := hg v hv
  obtain ⟨j,hj⟩ := hg w hw
  have hv' : flipAt (f v) i = v := by rw [hi,flip_twice]
  have hw' : flipAt (f v) j = w := by rw [he,hj,flip_twice]
  have hij := ht (f v) i j (hv'.symm ▸ (Finset.mem_filter.mp hv).1)
    (hw'.symm ▸ (Finset.mem_filter.mp hw).1)
  rw [← hv',← hw',hij]

theorem cuts_independent (hm : 3 ≤ m) (hr : cutRadii S r) (hs : separated 2 S) :
    illuminationNumber (cutBody S r) + S.card = 2^m + (cutBad S r).card := by
  have hm' : 1 ≤ m := by omega
  have hpair : cutPairs S r S = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    obtain ⟨v,hv,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨i,hi,_⟩ := Finset.mem_image.mp he
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mp hi).2.1.1
  have hu := cuts_bound hm hr (Finset.Subset.refl _) hs
  have hle : cutPenalty S r S ≤ (cutBad S r).card := by
    rw [cutPenalty,hpair,Finset.card_empty,add_zero]
    exact Finset.card_le_card fun _ h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  apply le_antisymm (hu.trans (Nat.add_le_add (le_refl _) hle))
  obtain ⟨A,hA,_,hopt⟩ := cut_optimum hm hr
  have hh := missing_charges (cut_bad_separated hm hr)
    (S := S) (fun v hv => (Finset.mem_filter.mp hv).2.1) A
  rw [Finset.card_sdiff_of_subset hA] at hh
  have hsub : cutBad S r ⊆ (cutBad S r).filter (hasNeighbor A) ∪ cutForced S r A := by
    intro v hv
    by_cases hn : hasNeighbor A v
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨hv,fun h => cut_disjoint hm' hs hv (hA h)⟩,?_⟩)
    apply Finset.eq_empty_of_forall_notMem
    exact fun i hi => hn ⟨i,(Finset.mem_filter.mp hi).2.1⟩
  have hh' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have := Finset.card_le_card hA
  have := cuts_general hm hr
  unfold cutPenalty at hopt
  omega

end NearCube
