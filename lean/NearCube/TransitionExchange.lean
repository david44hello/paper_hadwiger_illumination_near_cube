-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionSparse

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {E A B : Finset α} {f : α → Finset β} {m n : ℕ}

/-- An abstract version of the graph selection step in 8.5. Only the
bound of two incident vertices per edge is needed, even with repetitions. -/
theorem find_exchange (hm : 1 ≤ m) (hf : ∀ e ∈ E, (f e).card ≤ 2)
    (hd : (m-1)*(E.biUnion f).card + m*(m-1) < m*E.card) :
    ∃ A ⊆ E, m ≤ A.card ∧ A.card ≤ 2*m ∧ (A.biUnion f).card ≤ A.card+1 := by
  by_contra! hn
  let P := E.powerset.filter fun L => L.card ≤ 2*m ∧ (L.biUnion f).card ≤ L.card
  have hne : P.Nonempty := ⟨∅,by simp [P]⟩
  obtain ⟨L,hL,hmax⟩ := Finset.exists_max_image P Finset.card hne
  obtain ⟨hs,hc,hl⟩ := Finset.mem_filter.mp hL
  have hsub := Finset.mem_powerset.mp hs
  have hlt : L.card < m := by
    by_contra! hh
    have := hn L hsub hh hc
    omega
  have hb (B) (hB : B ⊆ E \ L) (hh : B.card ≤ m) (hu : (B.biUnion f).card ≤ B.card+1) :
      B.card < m := by
    by_contra! he
    exact (hn B (hB.trans Finset.sdiff_subset) he (by omega)).not_ge hu
  have ht (B) (hB : B ⊆ E \ L) (hp : B.Nonempty) (hh : B.card ≤ m) :
      B.card < (B.biUnion f).card := by
    by_contra! he
    have hdis : Disjoint B L := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp (hB h)).2
    have h' : B ∪ L ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (hB.trans Finset.sdiff_subset) hsub),?_⟩
      rw [Finset.union_biUnion,Finset.card_union_of_disjoint hdis]
      exact ⟨by omega,(Finset.card_union_le _ _).trans (Nat.add_le_add he hl)⟩
    have := hmax _ h'
    rw [Finset.card_union_of_disjoint hdis] at this
    have := Finset.card_pos.mpr hp
    omega
  have ht' := sparse_blocks hm (fun e h => hf e (Finset.mem_sdiff.mp h).1) hb ht
  have ha : (E \ L).biUnion f ⊆ E.biUnion f := by
    intro x hx
    obtain ⟨e,he,hh⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨e,(Finset.mem_sdiff.mp he).1,hh⟩
  have heq : E.card = (E \ L).card + L.card := by
    rw [Finset.card_sdiff_of_subset hsub,Nat.sub_add_cancel (Finset.card_le_card hsub)]
  apply hd.not_ge
  rw [heq,Nat.mul_add]
  exact Nat.add_le_add (ht'.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ha)))
    (Nat.mul_le_mul_left _ (by omega))

end NearCube
