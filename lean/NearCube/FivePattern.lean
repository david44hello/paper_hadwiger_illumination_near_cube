-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FiveData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem five_pattern {f : Coords 5} (σ : Equiv.Perm Five)
    (he : equalityFive (f (σ 0)) (f (σ 1)) (f (σ 2)) (f (σ 3)) (f (σ 4))) :
    shiftPattern f (σ 0) (σ 4) := by
  rcases he with ⟨hh,h1,h2,h3,hab,hac,had,hae,hbc,hbd⟩
  refine ⟨σ.injective.ne (by decide),hh,?_,?_⟩
  · intro j ha he
    obtain ⟨t,rfl⟩ := σ.surjective j
    fin_cases t
    · exact (ha rfl).elim
    · exact h1
    · exact h2
    · exact h3
    · exact (he rfl).elim
  intro i j hij hf
  have unique {l : Five} (hl : l ≠ i) (hh : nearTest (f i) (f l) = 1) : l = j := by
    by_contra h
    rw [hf l hl h] at hh
    contradiction
  have bad {b c : Five} (hbi : b ≠ i) (hci : c ≠ i) (hbc' : b ≠ c)
      (hb : nearTest (f i) (f b) = 1) (hc : nearTest (f i) (f c) = 1) : False :=
    hbc' ((unique hbi hb).trans (unique hci hc).symm)
  obtain ⟨t,rfl⟩ := σ.surjective i
  fin_cases t
  · exact (bad (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) hab hac).elim
  · rw [near_symm] at hab
    exact (bad (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) hab hbc).elim
  · rw [near_symm] at hac hbc
    exact (bad (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) hac hbc).elim
  · rw [near_symm] at had hbd
    exact (bad (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) had hbd).elim
  · rw [near_symm] at hae
    exact ⟨rfl,(unique (σ.injective.ne (by decide)) hae).symm⟩

end NearCube
