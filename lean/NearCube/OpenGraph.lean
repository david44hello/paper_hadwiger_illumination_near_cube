-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {A : Finset (Word m)} {v : Word m} {i : Fin m}

theorem independent_flip (h : separated 2 A) (hv : v ∈ A) (i : Fin m) :
    flipAt v i ∉ A := by
  intro hu
  have hne : v ≠ flipAt v i := by
    intro he
    have he' := congrFun he i
    cases hh : v i <;> simp [flipAt,hh] at he'
  have hd : hammingDist v (flipAt v i) ≤ 1 := by
    unfold hammingDist
    rw [← Finset.card_singleton i]
    apply Finset.card_le_card
    intro j hj
    apply Finset.mem_singleton.mpr
    by_contra hi
    exact (Finset.mem_filter.mp hj).2 (by simp [flipAt,hi])
  exact (by decide : ¬(2 ≤ 1)).elim ((h v hv _ hu hne).trans hd)

theorem open_leaf_neighbor (h : separated 2 A) (hl : leafAt A v i) :
    ∀ j, flipAt (flipAt v i) j ∉ A := by
  intro j
  by_cases hj : j = i
  · rw [hj,flip_twice]
    exact hl.1
  rw [flips_commute v (Ne.symm hj)]
  exact independent_flip h (hl.2.2 j hj) i

theorem leaf_card (hl : leafAt A v i) : (edgesIn A v).card ≤ 1 := by
  rw [← Finset.card_singleton i]
  apply Finset.card_le_card
  intro j hj
  apply Finset.mem_singleton.mpr
  exact Classical.byContradiction fun hh => (Finset.mem_filter.mp hj).2 (hl.2.2 j hh)

theorem two_live (hv : liveVertex A v) (hi : flipAt v i ∉ A)
    {j : Fin m} (hj : i ≠ j) (hk : flipAt (flipAt v i) j ∉ A) :
    liveVertex A (flipAt v i) := by
  refine ⟨hi,?_,?_⟩
  · have hsub : ({i,j} : Finset _) ⊆ edgesIn A (flipAt v i) := by
      refine Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)
      · simp [edgesIn,flip_twice,hv.1]
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
    simpa only [Finset.card_pair hj] using Finset.card_le_card hsub
  · intro hs
    have hh := hs.2 i
    rw [flip_twice] at hh
    have := leaf_card hh
    have := hv.2.1
    omega

theorem open_live_neighbors (hm : 3 ≤ m) (h : separated 2 A) (hv : liveVertex A v) :
    ∃ i j : Fin m, i ≠ j ∧ liveVertex A (flipAt v i) ∧ liveVertex A (flipAt v j) := by
  by_cases hall : ∀ j, flipAt v j ∉ A
  · have hh : ¬ ∀ i, ∀ j, j ≠ i → flipAt (flipAt v i) j ∈ A := by
      intro ht
      refine hv.2.2 ⟨hv.1,fun i => ⟨hall i,?_,ht i⟩⟩
      rw [flip_twice]; exact hv.1
    push Not at hh
    obtain ⟨i,j,hj,hij⟩ := hh
    refine ⟨i,j,hj.symm,two_live hv (hall i) hj.symm hij,two_live hv (hall j) hj ?_⟩
    rw [flips_commute v hj]
    exact hij
  push Not at hall
  obtain ⟨k,hk⟩ := hall
  have hl (i) (hi : i ∈ edgesIn A v) : liveVertex A (flipAt v i) := by
    have he := (Finset.mem_filter.mp hi).2
    have hine : i ≠ k := by rintro rfl; contradiction
    apply two_live hv he hine
    rw [flips_commute v hine]
    exact independent_flip h hk i
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hv.2.1
  exact ⟨i,j,hij,hl i hi,hl j hj⟩

end NearCube
