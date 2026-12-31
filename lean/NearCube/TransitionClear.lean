-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionGroup

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem pairs_charge (h : CenterChoice S B c m) (hc : crowded S k m)
    (hn : 2*m+2 ≤ n) (hk : k < n) (he : B.card = k+1)
    {J : Finset (Fin n)} (hj : ∀ j ∈ J, flipAt c j ∉ B)
    (hall : ∀ j ∈ J, ∃ i, flipAt c i ∈ B ∧ flipAt (flipAt c i) j ∈ S) :
    J.card ≤ ((B \ flipSet c).filter fun v => ¬ hammingDist v c ≤ 2).card := by
  let : NeZero n := ⟨by omega⟩
  choose! f hf using hall
  let G := fun i => J.filter fun j => f j = i
  let I := J.image f
  let F := fun i => groupBlocks c B i (G i)
  have hi (i) (hi : i ∈ I) : flipAt c i ∈ B := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (hf j hj).1
  have hne (i) (h1 : i ∈ I) (j) (h2 : j ∈ J) : i ≠ j := by
    rintro rfl
    exact hj _ h2 (hi _ h1)
  have hle (i) (h1 : i ∈ I) : (G i).card ≤ (F i).card := by
    apply group_charge h hc hn hk he (hi _ h1) (fun j h => hj j (Finset.mem_filter.mp h).1)
    intro j h
    obtain ⟨hj,heq⟩ := Finset.mem_filter.mp h
    rw [← heq]
    exact (hf j hj).2
  have hdis : (I : Set (Fin n)).PairwiseDisjoint F := by
    intro i h1 p h2 hip
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨j,hj,hv⟩ := (Finset.mem_filter.mp hv).2.2
    obtain ⟨q,hq,hv'⟩ := (Finset.mem_filter.mp hv').2.2
    obtain ⟨hj1,hj2⟩ := Finset.mem_filter.mp hj
    obtain ⟨hq1,hq2⟩ := Finset.mem_filter.mp hq
    exact pairs_apart (hne i h1 j hj1) (hne p h2 q hq1) hip (hne i h1 q hq1)
      (hne p h2 j hj1).symm (by rintro rfl; exact hip (hj2.symm.trans hq2)) hv hv'
  have hs : I.biUnion F ⊆ (B \ flipSet c).filter fun v => ¬ hammingDist v c ≤ 2 := by
    intro v hv
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨h,hh,_⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨h,hh.not_ge⟩
  apply le_trans _ (Finset.card_le_card hs)
  rw [Finset.card_biUnion hdis,Finset.card_eq_sum_card_fiberwise (s := J) (t := I) (f := f)
    (fun _ => Finset.mem_image_of_mem _)]
  exact Finset.sum_le_sum hle

def clearAt (c : Word n) (B S : Finset (Word n)) (j : Fin n) : Prop :=
  flipAt c j ∉ S ∧ ∀ i, flipAt c i ∈ B → flipAt (flipAt c i) j ∉ S

theorem clear_coordinate (h : CenterChoice S B c m) (hc : crowded S k m)
    (hn : 2*m+2 ≤ n) (hk : k+1 < n) (he : B.card = k+1) :
    ∃ j, clearAt c B S j := by
  by_contra hn'
  let J := (flipsInto c B)ᶜ
  have hj (j) (h : j ∈ J) : flipAt c j ∉ B := fun hh =>
    Finset.mem_compl.mp h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  let p := fun j => flipAt c j ∈ S
  have hl := leaf_charge h (J := J.filter p) (fun _ h => (Finset.mem_filter.mp h).2)
    (fun j h => hj j (Finset.mem_filter.mp h).1)
  have hfail (j) (h' : j ∈ J.filter fun j => ¬p j) :
      ∃ i, flipAt c i ∈ B ∧ flipAt (flipAt c i) j ∈ S := by
    by_contra! hx
    exact hn' ⟨j,(Finset.mem_filter.mp h').2,hx⟩
  have hp := pairs_charge h hc hn (by omega) he (fun j h => hj j (Finset.mem_filter.mp h).1) hfail
  have h1 := Finset.card_filter_add_card_filter_not (s := J) p
  have h2 := Finset.card_filter_add_card_filter_not (s := B \ flipSet c) (fun v => hammingDist v c ≤ 2)
  have hbound : J.card ≤ (B \ flipSet c).card := by
    rw [← h1,← h2]
    exact Nat.add_le_add hl hp
  have h3 : J.card = n - (B ∩ flipSet c).card := by simp [J,Finset.card_compl,into_count]
  have h4 := Finset.card_inter_add_card_sdiff B (flipSet c)
  omega

end NearCube
