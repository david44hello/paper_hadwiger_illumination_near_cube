-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SevenSpace

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {X Y Z U V W T : Finset (Word 7)} {x y z w h : Word 7}

local infixl:65 " ⊕₇ " => wordShift

def orthoSeven (W : Finset (Word 7)) (h : Word 7) :=
  W.filter fun x => singularSeven (x ⊕₇ h)

theorem seven_half (hW : spaceSeven W) (hh : singularSeven h) :
    4 ≤ (orthoSeven W h).card := by
  let H := orthoSeven W h
  have hs : H ⊆ W := Finset.filter_subset _ _
  by_cases he : W \ H = ∅
  · have ht := Finset.card_sdiff_of_subset hs
    rw [he,Finset.card_empty,hW.2.2] at ht
    change 4 ≤ H.card
    omega
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hne (y) (hy : y ∈ W \ H) : ¬ singularSeven (y ⊕₇ h) :=
    fun hz => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1,hz⟩)
  have hsub : translateSeven (W \ H) x ⊆ H := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    have hx' := (Finset.mem_sdiff.mp hx).1
    have hy' := (Finset.mem_sdiff.mp hy).1
    exact Finset.mem_filter.mpr ⟨seven_closed hW hx' hy',
      seven_quadratic (seven_singular hW hx') (seven_singular hW hy') hh (hW.2.1 x hx' y hy')
        (iff_of_false (hne x hx) (hne y hy))⟩
  have ht := Finset.card_le_card hsub
  rw [seven_size,Finset.card_sdiff_of_subset hs,hW.2.2] at ht
  change 4 ≤ H.card
  omega

theorem seven_replace (hW : spaceSeven W) (hh : singularSeven h) :
    ∃ V, spaceSeven V ∧ h ∈ V ∧ orthoSeven W h ⊆ V ∧ 4 ≤ (W ∩ V).card := by
  let H := orthoSeven W h
  have hs : H ⊆ W := Finset.filter_subset _ _
  have h0 : nullSeven ∈ H := Finset.mem_filter.mpr ⟨hW.1,by simpa using hh⟩
  have hb : 4 ≤ H.card := seven_half hW hh
  by_cases hn : h ∈ W
  · exact ⟨W,hW,hn,hs,by simp [hW.2.2]⟩
  let V := H ∪ translateSeven H h
  have hcl : cliqueSeven H := fun _ hx _ hy => hW.2.1 _ (hs hx) _ (hs hy)
  have hc (x) (hx : x ∈ H) (y) (hy : y ∈ translateSeven H h) :
      singularSeven (x ⊕₇ y) := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rw [shift_comm h z,← seven_assoc]
    exact seven_quadratic (seven_singular hW (hs hx)) (seven_singular hW (hs hz)) hh
      (hcl x hx z hz) (iff_of_true (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hz).2)
  have hv : cliqueSeven V := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with h1|h1 <;> rcases Finset.mem_union.mp hy with h2|h2
    · exact hcl x h1 y h2
    · exact hc x h1 y h2
    · rw [shift_comm]; exact hc y h2 x h1
    exact seven_clique_shift hcl h x h1 y h2
  have hd : Disjoint H (translateSeven H h) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have he := seven_closed hW (hs (seven_mem.mp hx')) (hs hx)
    rw [seven_assoc,seven_self,seven_zero] at he
    contradiction
  have hsize : V.card = 8 := by
    have hu := seven_size_bound (family_of_clique hv).1
    have he : V.card = H.card + H.card := by
      rw [show V = H ∪ translateSeven H h from rfl,Finset.card_union_of_disjoint hd,seven_size]
    omega
  have hi : H ⊆ V := Finset.subset_union_left
  exact ⟨V,⟨hi h0,hv,hsize⟩,Finset.mem_union_right _ (seven_mem.mpr (by rwa [seven_self])),
    hi,hb.trans (Finset.card_le_card (Finset.subset_inter hs hi))⟩

theorem seven_extend (hx : cliqueSeven X) (hz : nullSeven ∈ X) :
    ∃ W, spaceSeven W ∧ X ⊆ W := by
  let L := Finset.univ.filter spaceSeven
  obtain ⟨U,hU⟩ := seven_start
  have hn : L.Nonempty := ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU⟩⟩
  obtain ⟨W,hw,hmax⟩ := Finset.exists_max_image L (fun W => (X ∩ W).card) hn
  have hW := (Finset.mem_filter.mp hw).2
  refine ⟨W,hW,?_⟩
  intro x h
  by_contra he
  obtain ⟨V,hV,hv,hs,_⟩ := seven_replace hW (show singularSeven x by simpa using hx x h _ hz)
  have hsub : X ∩ W ⊂ X ∩ V := by
    refine ⟨?_,fun h' => he (Finset.mem_inter.mp (h' (Finset.mem_inter.mpr ⟨h,hv⟩))).2⟩
    intro y hy
    obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_inter.mpr ⟨hy,hs (Finset.mem_filter.mpr ⟨hy',hx y hy x h⟩)⟩
  exact (Finset.card_lt_card hsub).not_ge (hmax V (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hV⟩))

end NearCube
