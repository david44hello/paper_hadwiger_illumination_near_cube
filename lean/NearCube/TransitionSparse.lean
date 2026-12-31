-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionBlock

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {E A B : Finset α} {f : α → Finset β} {m n : ℕ}

/-- If a block of size m cannot be chosen and every smaller nonempty
block has more endpoints than edges, each piece loses at least one edge
per m vertices. The statement also allows one-element supports. -/
theorem sparse_blocks (hm : 1 ≤ m) (hf : ∀ e ∈ E, (f e).card ≤ 2)
    (hb : ∀ B ⊆ E, B.card ≤ m → (B.biUnion f).card ≤ B.card+1 → B.card < m)
    (ht : ∀ B ⊆ E, B.Nonempty → B.card ≤ m → B.card < (B.biUnion f).card) :
    m*E.card ≤ (m-1)*(E.biUnion f).card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h : E.Nonempty
    case neg => simp [Finset.not_nonempty_iff_eq_empty.mp h]
    obtain ⟨B,hs,hB,hl,hu,hd⟩ := thin_block hm h hf hb
    have hlt : E \ B ⊂ E := by
      refine ⟨Finset.sdiff_subset,?_⟩
      intro he
      obtain ⟨v,hv⟩ := hB
      exact (Finset.mem_sdiff.mp (he (hs hv))).2 hv
    have hrem := ih _ hlt (fun e he => hf e (hlt.1 he))
      (fun C hC => hb C (hC.trans hlt.1)) (fun C hC => ht C (hC.trans hlt.1))
    have hc : (B.biUnion f).card = B.card+1 := le_antisymm hu (ht B hs hB hl.le)
    have hsmall : m*B.card ≤ (m-1)*(B.biUnion f).card := by
      rw [hc,Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
      omega
    have he : (E.biUnion f).card = (B.biUnion f).card + ((E \ B).biUnion f).card := by
      rw [← Finset.card_union_of_disjoint hd,← Finset.union_biUnion,Finset.union_sdiff_of_subset hs]
    have he' : E.card = B.card + (E \ B).card := by rw [Finset.card_sdiff_of_subset hs]; have := Finset.card_le_card hs; omega
    rw [he,he',Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add hsmall hrem

end NearCube
