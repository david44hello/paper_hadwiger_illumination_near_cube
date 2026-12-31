-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatData
public import NearCube.OpenRadii

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

theorem cut_row_pair (hm : 3 ≤ m) (hr : cutRadii S r) (hw : flipAt v i ∈ S)
    (ha : ∀ k, 0 < a k) (hij : i ≠ j)
    (h : a i * r (flipAt v i) j ≤ a j * r (flipAt v i) i) :
    cutRow r v a i := by
  have hc := hr.1 _ hw
  have hj := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩
  have hne : ((Finset.univ.erase i).erase j).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem hj,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  unfold cutRow
  rw [← Finset.add_sum_erase _ _ hj]
  exact ((div_le_div_iff₀ (hc i).1 (hc j).1).mpr h).trans_lt
    (lt_add_of_pos_right _ (Finset.sum_pos (fun k _ => div_pos (ha _) (hc k).1) hne))

theorem cut_bad_separated (hm : 3 ≤ m) (hr : cutRadii S r) :
    oneNeighbor (cutBad S r) := by
  intro v p q hp hq
  by_contra hpq
  have hv : v ∈ S := by
    simpa [flip_twice] using (Finset.mem_filter.mp hp).2.1 p
  let y := flipAt (flipAt v p) q
  have hne : (S ×ˢ (Finset.univ : Finset (Fin m))).Nonempty :=
    ⟨(v,p),Finset.mem_product.mpr ⟨hv,Finset.mem_univ _⟩⟩
  obtain ⟨⟨u,k⟩,hu,hmin⟩ := Finset.exists_min_image _ (fun z => r z.1 z.2) hne
  have hpos := (hr.1 u (Finset.mem_product.mp hu).1 k).1
  obtain ⟨i,j,a,hord,hij,ha,hi,hj,hl,h1,h2⟩ :=
    square_order (r := r v) (s := r y) hpq (fun l => (hr.1 v hv l).1) hpos
  have hbad : flipAt v i ∈ cutBad S r ∧ flipAt (flipAt v i) j = y := by
    rcases hord with ⟨h,h'⟩|⟨h,h'⟩
    · rw [h,h']; exact ⟨hp,rfl⟩
    rw [h,h']; exact ⟨hq,flips_commute v (Ne.symm hpq)⟩
  obtain ⟨_,hs,hn⟩ := Finset.mem_filter.mp hbad.1
  refine hn ⟨a,ha,fun l => ?_⟩
  by_cases hli : l = i
  · subst l
    apply cut_row_pair hm hr (hs i) ha hij
    rw [flip_twice]; exact h1
  by_cases hlj : l = j
  · subst l
    apply cut_row_pair hm hr (hs j) ha hij.symm
    rw [hbad.2]; exact h2
  apply cut_row_pair hm hr (hs l) ha hli
  have hc := hr.1 _ (hs l)
  have hu' : r u k ≤ r (flipAt (flipAt v i) l) l :=
    hmin (_,l) (Finset.mem_product.mpr ⟨hs l,Finset.mem_univ _⟩)
  exact (mul_le_of_le_one_right (ha l).le (hc i).2).trans
    (((hl l hli hlj).trans hu').trans (le_mul_of_one_le_left (hc l).1.le hi))

end NearCube
