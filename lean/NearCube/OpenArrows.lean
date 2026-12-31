-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenPlan

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)}
  {x z : Euc m} {v u : Word m} {i j : Fin m} {A : Finset (Word m)}

theorem arrow_choice (hm : 3 ≤ m) (hs : separated 2 A)
    (hn : ∀ v ∉ A, hasNeighbor A v) (F : Set (Euc m)) (P : Word m → OpenPlan m) :
    ∃ π, goodArrows A F P π := by
  obtain ⟨f,hf,hg⟩ := match_live (A := A) (fun _ => open_live_neighbors hm hs)
  have hone (v : Word m) : ∃ i : Fin m, (v ∉ A → flipAt v i ∉ A) ∧
      (activeStar A F v → i = (P v).first) ∧
      (∀ h : liveVertex A v, i = f ⟨v,h⟩) := by
    by_cases h : liveVertex A v
    · exact ⟨f ⟨v,h⟩,fun _ => (hf ⟨v,h⟩).1,fun hh => (h.2.2 hh.1).elim,fun _ => rfl⟩
    by_cases h' : activeStar A F v
    · exact ⟨(P v).first,fun _ => (h'.1.2 _).1,fun _ => rfl,fun hh => (h hh).elim⟩
    by_cases h'' : v ∈ A
    · exact ⟨⟨0,by omega⟩,fun hh => (hh h'').elim,fun hh => (h' hh).elim,fun hh => (h hh).elim⟩
    obtain ⟨i,hi⟩ := hn v h''
    exact ⟨i,fun _ => hi,fun hh => (h' hh).elim,fun hh => (h hh).elim⟩
  choose π hp hstar hπ using hone
  have notBoth (v) (hv : liveVertex A v) : π (flipAt v (π v)) ≠ π v := by
    rw [hπ v hv]
    have hfu := hf ⟨v,hv⟩
    rw [hπ _ hfu]
    exact hg ⟨v,hv⟩ ⟨_,hfu⟩ rfl
  refine ⟨π,hp,hstar,?_⟩
  intro v hv he
  by_cases ht : starCenter A v
  · exact Or.inl ht
  right
  by_contra hh
  have hleaf : leafAt A v (π v) := by
    refine ⟨hv,hp v hv,fun j hj => ?_⟩
    by_contra hj'
    have hsub : ({j,π v} : Finset _) ⊆ edgesIn A v :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩)
        (Finset.singleton_subset_iff.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp v hv⟩))
    have hh' := Finset.card_le_card hsub
    rw [Finset.card_pair hj] at hh'
    exact notBoth v ⟨hv,hh',ht⟩ he
  have hfull : edgesIn A (flipAt v (π v)) = Finset.univ := by
    ext j
    simp [edgesIn,open_leaf_neighbor hs hleaf j]
  have hdeg : 2 ≤ (edgesIn A (flipAt v (π v))).card := by
    rw [hfull,Finset.card_univ,Fintype.card_fin]; omega
  apply notBoth _ ⟨hp v hv,hdeg,hh⟩
  rw [he,flip_twice]

theorem star_second {c : Word m} (hs : starCenter A v)
    (hc : starCenter A c) {l : Fin m} (h : c = flipAt (flipAt v i) l) : c = v := by
  have hli : l = i := by
    by_contra hne
    exact hc.1 (h.symm ▸ (hs.2 i).2.2 l hne)
  rw [h,hli,flip_twice]

end NearCube
