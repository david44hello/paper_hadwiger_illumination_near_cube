-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatUpper
public import NearCube.FlatLower

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

theorem cut_empty_penalty (hm : 3 ≤ m) (hr : cutRadii S r) :
    cutPenalty S r ∅ = 0 := by
  have hf : cutForced S r ∅ = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp hv
    obtain ⟨i,hi⟩ := cut_short hm hr (Finset.mem_sdiff.mp hb).1
    have hu : i ∈ cutFree r ∅ v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.notMem_empty _,hi⟩
    simp [he] at hu
  have hp : cutPairs S r ∅ = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    obtain ⟨v,hv,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨i,hi,_⟩ := Finset.mem_image.mp he
    obtain ⟨_,ht,_,hh,_⟩ := Finset.mem_filter.mp hi
    have hne : (Finset.univ.erase i).Nonempty := by
      rw [← Finset.card_pos,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,Fintype.card_fin]; omega
    obtain ⟨j,hj⟩ := hne
    have h := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2.1 j
    have hsmall : r (flipAt v j) j < 1 := by
      linarith [hr.2 _ ht.1 j h,(hr.1 _ ht.1 j).1]
    have hu : j ∈ cutFree r ∅ v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.notMem_empty _,hsmall⟩
    exact (Finset.mem_erase.mp hj).1 (Finset.mem_singleton.mp (hh ▸ hu))
  simp [cutPenalty,hf,hp]

theorem cut_optimum (hm : 3 ≤ m) (hr : cutRadii S r) :
    ∃ A ⊆ S, separated 2 A ∧ cutSave S r + cutPenalty S r A = A.card := by
  have he : separated 2 (∅ : Finset (Word m)) := fun v hv => (Finset.notMem_empty v hv).elim
  have hne : (S.powerset.filter (separated 2)).Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S,he⟩⟩
  by_cases hz : cutSave S r = 0
  · exact ⟨∅,Finset.empty_subset _,he,by simp [hz,cut_empty_penalty hm hr]⟩
  obtain ⟨A,hA,h⟩ := Finset.exists_mem_eq_sup _ hne (fun A => A.card - cutPenalty S r A)
  change cutSave S r = A.card - cutPenalty S r A at h
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hA
  exact ⟨A,Finset.mem_powerset.mp h1,h2,by omega⟩

theorem cuts_general (hm : 3 ≤ m) (hr : cutRadii S r) :
    illuminationNumber (cutBody S r) + cutSave S r = 2^m := by
  obtain ⟨A,hA,hs,h⟩ := cut_optimum hm hr
  have h1 := cuts_lower hm hr
  have h2 := cuts_bound hm hr hA hs
  omega

end NearCube
