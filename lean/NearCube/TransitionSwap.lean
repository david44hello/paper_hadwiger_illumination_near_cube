-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionLayer

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem layer_swap (hs : B ⊆ S) (hb : separated 2 B) (hh : A ⊆ S)
    (ha : separated 2 A) (hd : Disjoint A B) (hY : Y ⊆ B)
    (h : ∀ v ∈ A, ∀ i, flipAt v i ∈ B → flipAt v i ∈ Y) (c : Word n) :
    ∃ D ⊆ S, separated 2 D ∧ D.card + Y.card = A.card+B.card ∧
      (D \ flipSet c).card + (Y \ flipSet c).card =
        (A \ flipSet c).card + (B \ flipSet c).card := by
  have hd' := Disjoint.mono_right (show B \ Y ⊆ B from Finset.sdiff_subset) hd
  refine ⟨A ∪ (B \ Y), Finset.union_subset hh (Finset.sdiff_subset.trans hs),
    join_sep ha (sub_sep hb Finset.sdiff_subset) (fun v hv i hi =>
      (Finset.mem_sdiff.mp hi).2 (h v hv i (Finset.mem_sdiff.mp hi).1)),?_,?_⟩
  · rw [Finset.card_union_of_disjoint hd',add_assoc,Finset.card_sdiff_add_card_eq_card hY]
  have he : (A ∪ (B \ Y)) \ flipSet c =
      (A \ flipSet c) ∪ ((B \ flipSet c) \ (Y \ flipSet c)) := by
    ext w
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hd'' : Disjoint (A \ flipSet c) ((B \ flipSet c) \ (Y \ flipSet c)) :=
    hd.mono Finset.sdiff_subset (Finset.sdiff_subset.trans Finset.sdiff_subset)
  rw [he,Finset.card_union_of_disjoint hd'',add_assoc,Finset.card_sdiff_add_card_eq_card]
  exact fun _ h => Finset.mem_sdiff.mpr ⟨hY (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩

theorem layer_swap_leaves (hs : B ⊆ S) (hb : separated 2 B) (hh : A ⊆ S)
    (h : ∀ x ∈ A, hammingDist x c = 2 ∧ x ∉ B ∧ ∀ v ∈ B \ flipSet c, x ∉ flipSet v)
    (hu : (A.biUnion fun x => flipSet x ∩ flipSet c).card ≤ A.card+1) :
    ∃ D ⊆ S, separated 2 D ∧ B.card ≤ D.card + 1 ∧
      (D \ flipSet c).card = A.card + (B \ flipSet c).card := by
  let Y := B ∩ (A.biUnion fun x => flipSet x ∩ flipSet c)
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun x hx => (h x hx).2.1
  have hy : Y.card ≤ A.card+1 := (Finset.card_le_card Finset.inter_subset_right).trans hu
  have hsub (x) (hx : x ∈ A) (i) (hi : flipAt x i ∈ B) : flipAt x i ∈ Y := by
    have hv : flipAt x i ∈ flipSet c := by
      by_contra he
      exact (h x hx).2.2 _ (Finset.mem_sdiff.mpr ⟨hi,he⟩) (flip_reverse (flip_in_set x i))
    exact Finset.mem_inter.mpr ⟨hi,Finset.mem_biUnion.mpr ⟨x,hx,
      Finset.mem_inter.mpr ⟨flip_in_set x i,hv⟩⟩⟩
  obtain ⟨D,hD,hsep,hc,hl⟩ := layer_swap (Y := Y) hs hb hh (layer_two_sep (fun x hx => (h x hx).1)) hd
    Finset.inter_subset_left hsub c
  have he : Y \ flipSet c = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h1).2
    exact h2 (Finset.mem_inter.mp hx).2
  have ha : A \ flipSet c = A := by
    ext x
    rw [Finset.mem_sdiff]
    exact ⟨And.left,fun hx => ⟨hx,by rw [flip_exact_one,(h x hx).1]; decide⟩⟩
  rw [he,Finset.card_empty,add_zero,ha] at hl
  exact ⟨D,hD,hsep,by omega,hl⟩

end NearCube
