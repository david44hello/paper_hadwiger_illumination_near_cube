-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {E A B : Finset α} {f : α → Finset β} {m n : ℕ}

/-- In the absence of a block of m edges on at most m+1 vertices, any
maximal smaller block with one vertex to spare is isolated. -/
theorem thin_block (hm : 1 ≤ m) (hE : E.Nonempty) (hf : ∀ e ∈ E, (f e).card ≤ 2)
    (hb : ∀ B ⊆ E, B.card ≤ m → (B.biUnion f).card ≤ B.card+1 → B.card < m) :
    ∃ B ⊆ E, B.Nonempty ∧ B.card < m ∧ (B.biUnion f).card ≤ B.card+1 ∧
      Disjoint (B.biUnion f) ((E \ B).biUnion f) := by
  let P := E.powerset.filter fun B => B.card ≤ m ∧ (B.biUnion f).card ≤ B.card+1
  obtain ⟨e,he⟩ := hE
  have hne : P.Nonempty := by
    refine ⟨{e},Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he),?_⟩⟩
    simpa using And.intro hm (hf e he)
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image P Finset.card hne
  obtain ⟨hs,hc,hu⟩ := Finset.mem_filter.mp hB
  have hsub := Finset.mem_powerset.mp hs
  have hlt := hb B hsub hc hu
  have hnon : B.Nonempty := by
    have he' : ({e}:Finset α) ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he),by simpa using And.intro hm (hf e he)⟩
    exact Finset.card_pos.mp (by simpa using hmax _ he')
  refine ⟨B,hsub,hnon,hlt,hu,Finset.disjoint_left.mpr ?_⟩
  intro v hv hv'
  obtain ⟨x,hx,hv''⟩ := Finset.mem_biUnion.mp hv'
  obtain ⟨hxe,hxn⟩ := Finset.mem_sdiff.mp hx
  have h1 := Finset.card_union_add_card_inter (f x) (B.biUnion f)
  have h2 := Finset.card_pos.mpr (show (f x ∩ B.biUnion f).Nonempty from
    ⟨v,Finset.mem_inter.mpr ⟨hv'',hv⟩⟩)
  have ha : insert x B ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxe hsub),?_⟩
    rw [Finset.card_insert_of_notMem hxn,Finset.biUnion_insert]
    have := hf x hxe
    omega
  have hle := hmax _ ha
  rw [Finset.card_insert_of_notMem hxn] at hle
  omega

end NearCube
