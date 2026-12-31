-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatRows

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

variable {V : CutPool m}

theorem cut_pair_member {e : Finset (Word m)} (he : e ∈ cutPairs S r A) (hv : v ∈ e) :
    v ∈ cutBad S r \ A ∧ ∃ i, cutFree r A v = {i} ∧ e = {v,flipAt v i} := by
  obtain ⟨w,hw,he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨_,_,hu,h1,h2⟩ := Finset.mem_filter.mp hi
  rcases Finset.mem_insert.mp hv with rfl|hv
  · exact ⟨hw,i,h1,rfl⟩
  rw [Finset.mem_singleton] at hv
  subst v
  exact ⟨hu,i,h2,by rw [flip_twice,Finset.pair_comm]⟩

theorem cut_penalty_le {E : Finset (Word m)} (hc : coversPenalty S r A E) :
    cutPenalty S r A ≤ E.card := by
  have h (e) (he : e ∈ cutPairs S r A) : ∃ v ∈ e, v ∈ E \ cutForced S r A := by
    obtain ⟨v,hv,hv'⟩ := hc.2 e he
    obtain ⟨_,i,hi,_⟩ := cut_pair_member he hv
    refine ⟨v,hv,Finset.mem_sdiff.mpr ⟨hv',fun hh => ?_⟩⟩
    have h := (Finset.mem_filter.mp hh).2
    simp [hi] at h
  choose! f hf hg using h
  have hinj : Set.InjOn f (cutPairs S r A : Set (Finset (Word m))) := by
    intro e he e' he' heq
    obtain ⟨_,i,hi,ei⟩ := cut_pair_member he (hf e he)
    obtain ⟨_,j,hj,ej⟩ := cut_pair_member he' (hf e' he')
    rw [heq] at hi ei
    have hij : i = j := by simpa using hi.symm.trans hj
    rw [hij] at ei
    exact ei.trans ej.symm
  have hle : (cutPairs S r A).card ≤ (E \ cutForced S r A).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hg)
  rw [Finset.card_sdiff_of_subset hc.1] at hle
  have h1 := Finset.card_le_card hc.1
  unfold cutPenalty
  omega

theorem cut_penalty_choice (S : Finset (Word m)) (r : Word m → Coords m) (A : Finset (Word m)) :
    ∃ E ⊆ cutBad S r \ A, E.card ≤ cutPenalty S r A ∧ coversPenalty S r A E := by
  have h (e) (he : e ∈ cutPairs S r A) : ∃ v, v ∈ e := by
    obtain ⟨v,_,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨v,by simp⟩
  choose! f hf using h
  refine ⟨cutForced S r A ∪ (cutPairs S r A).image f,Finset.union_subset
    (Finset.filter_subset _ _) ?_,?_,Finset.subset_union_left,?_⟩
  · exact Finset.image_subset_iff.mpr fun e he => (cut_pair_member he (hf e he)).1
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (le_refl _) Finset.card_image_le)
  exact fun e he => ⟨f e,hf e he,Finset.mem_union_right _ (Finset.mem_image_of_mem f he)⟩

theorem pool_size (V : CutPool m) :
    2^m + (poolDoubles V).card ≤ V.card + (unusedPool V).card := by
  let U := V.image Prod.fst
  have h (v) (hv : v ∈ U) : ∃ a, (v,a) ∈ V := by
    obtain ⟨⟨w,a⟩,hw,he⟩ := Finset.mem_image.mp hv
    change w = v at he
    subst w
    exact ⟨a,hw⟩
  choose! f hf using h
  let R := U.image fun v => (v,f v)
  have hR : R ⊆ V := Finset.image_subset_iff.mpr hf
  have hsize : R.card = U.card :=
    Finset.card_image_of_injective U (fun _ _ he => congrArg Prod.fst he)
  have hsub : poolDoubles V ⊆ (V \ R).image Prod.fst := by
    intro v hv
    obtain ⟨_,a,b,ha,hb,hne⟩ := Finset.mem_filter.mp hv
    have hh (u) (hu : (v,u) ∈ V) (hu' : f v ≠ u) : v ∈ (V \ R).image Prod.fst := by
      refine Finset.mem_image.mpr ⟨(v,u),Finset.mem_sdiff.mpr ⟨hu,?_⟩,rfl⟩
      intro hm
      obtain ⟨w,_,he⟩ := Finset.mem_image.mp hm
      rcases Prod.mk.inj he with ⟨rfl,rfl⟩
      exact hu' rfl
    by_cases h : f v = a
    · exact hh _ hb (h.symm ▸ hne)
    exact hh _ ha h
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_sdiff_of_subset hR,hsize] at hle
  have h1 := Finset.card_le_card hR
  have h2 : (unusedPool V).card + U.card = 2^m := by
    change Uᶜ.card + U.card = _
    rw [Finset.card_compl_add_card]
    simp [Word]
  omega

end NearCube
