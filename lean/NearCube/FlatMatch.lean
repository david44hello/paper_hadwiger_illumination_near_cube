-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

theorem cut_no_clash (hr : cutRadii S r) (ht : oneNeighbor (cutBad S r))
    {E : Finset (Word m)} (hE : cutForced S r A ⊆ E) (hp : ∀ e ∈ cutPairs S r A, ∃ v ∈ e, v ∈ E) :
    ∃ f : {v // v ∈ (cutBad S r \ A) \ E} → Fin m,
      (∀ v, f v ∈ cutFree r A v.val) ∧
      ∀ v w, flipAt v.val (f v) = w.val → cutTouch S r v.val (f v) → f w ≠ f v := by
  let X := {v // v ∈ (cutBad S r \ A) \ E}
  have h (v : X) : ∃ i ∈ cutFree r A v.val, flipAt v.val i ∈ cutBad S r →
      ∀ j ∈ cutFree r A v.val, flipAt v.val j ∈ cutBad S r := by
    obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp v.property
    have hne : (cutFree r A v.val).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      exact fun he => hn (hE (Finset.mem_filter.mpr ⟨hv,he⟩))
    by_cases ha : ∀ j ∈ cutFree r A v.val, flipAt v.val j ∈ cutBad S r
    · obtain ⟨i,hi⟩ := hne
      exact ⟨i,hi,fun _ => ha⟩
    push Not at ha
    obtain ⟨i,hi,hh⟩ := ha
    exact ⟨i,hi,fun he => (hh he).elim⟩
  choose f hf hg using h
  have hs (v : X) (hv : flipAt v.val (f v) ∈ cutBad S r) :
      cutFree r A v.val = {f v} := by
    ext i
    rw [Finset.mem_singleton]
    exact ⟨fun hi => ht _ _ _ (hg v hv i hi) hv,fun hi => hi.symm ▸ hf v⟩
  refine ⟨f,hf,?_⟩
  intro v w he hc hfe
  obtain ⟨hv,hv'⟩ := Finset.mem_sdiff.mp v.property
  obtain ⟨hw,hw'⟩ := Finset.mem_sdiff.mp w.property
  have hs1 := hs v (by rw [he]; exact (Finset.mem_sdiff.mp hw).1)
  have hs2 := hs w (by rw [hfe,← he,flip_twice]; exact (Finset.mem_sdiff.mp hv).1)
  have hpair : ({v.val,w.val} : Finset _) ∈ cutPairs S r A := by
    refine Finset.mem_biUnion.mpr ⟨v.val,hv,Finset.mem_image.mpr ⟨f v,?_,by rw [he]⟩⟩
    rw [hfe] at hs2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,by rw [he]; exact hw,hs1,by rw [he]; exact hs2⟩
  obtain ⟨u,hu,hu'⟩ := hp _ hpair
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact hv' hu'
  exact hw' hu'

end NearCube
