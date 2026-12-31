-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatProper
public import NearCube.FlatPool

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

variable {V : CutPool m}

variable {E : Finset (Word m)}
  {f : {v // v ∈ (cutBad S r \ A) \ E} → Fin m}

theorem cut_good (hr : cutRadii S r) (h : v ∉ cutBad S r) :
    ∃ a : Coords m, (∀ i, 0 < a i) ∧ ∀ i, flipAt v i ∈ S → cutRow r v a i := by
  by_cases hs : ∀ i, flipAt v i ∈ S
  · have h' : ∃ a, (∀ i, 0 < a i) ∧ ∀ i, cutRow r v a i := by
      by_contra hn
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hn⟩)
    obtain ⟨a,ha,hh⟩ := h'
    exact ⟨a,ha,fun i _ => hh i⟩
  push Not at hs
  obtain ⟨j,hj⟩ := hs
  obtain ⟨a,ha,hh⟩ := cut_proper hr v j
  exact ⟨a,ha,fun i hi => hh i (by rintro rfl; contradiction) hi⟩

theorem cut_slot (hm : 3 ≤ m) (hr : cutRadii S r) (hE : E ⊆ cutBad S r \ A)
    (hf : ∀ u, f u ∈ cutFree r A u.val) (hv : v ∉ A) :
    ∃ V : CutPool m, poolPositive V ∧ hasCorner V S r v ∧
      V.card ≤ 1 + (if v ∈ E then 1 else 0) ∧
      ∀ i, flipAt v i ∈ S → ¬ supplies V r v i →
        ∃ h : v ∈ (cutBad S r \ A) \ E, f ⟨v,h⟩ = i := by
  by_cases he : v ∈ E
  · obtain ⟨j,hj⟩ := cut_short hm hr (Finset.mem_sdiff.mp (hE he)).1
    have hne : (Finset.univ.erase j).Nonempty := by
      rw [← Finset.card_pos,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨k,hk⟩ := hne
    obtain ⟨a,ha,ha'⟩ := cut_proper hr v j
    obtain ⟨b,hb,hb'⟩ := cut_proper hr v k
    refine ⟨{(v,a),(v,b)},?_,⟨a,by simp,fun i hi ht =>
      ha' i (by rintro rfl; linarith) hi⟩,?_,?_⟩
    · intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact ha
      exact hb
    · rw [if_pos he]
      exact Finset.card_le_two
    intro i hi hn
    exfalso
    apply hn
    by_cases hij : i = j
    · subst i
      exact ⟨b,by simp,hb' j (Ne.symm (Finset.mem_erase.mp hk).1) hi⟩
    exact ⟨a,by simp,ha' i hij hi⟩
  by_cases ht : v ∈ cutBad S r
  · have hx := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ht,hv⟩,he⟩
    let j := f ⟨v,hx⟩
    have hj : r (flipAt v j) j < 1 := (Finset.mem_filter.mp (hf ⟨v,hx⟩)).2.2
    obtain ⟨a,ha,ha'⟩ := cut_proper hr v j
    refine ⟨{(v,a)},?_,⟨a,by simp,fun i hi heq =>
      ha' i (by rintro rfl; linarith) hi⟩,by simp [he],?_⟩
    · intro p hp; rw [Finset.mem_singleton.mp hp]; exact ha
    intro i hi hn
    exact ⟨hx,by
      change j = i
      by_contra hh
      exact hn ⟨a,by simp,ha' i (Ne.symm hh) hi⟩⟩
  obtain ⟨a,ha,ha'⟩ := cut_good hr ht
  refine ⟨{(v,a)},?_,⟨a,by simp,fun i hi _ => ha' i hi⟩,by simp [he],?_⟩
  · intro p hp; rw [Finset.mem_singleton.mp hp]; exact ha
  exact fun i hi hn => (hn ⟨a,by simp,ha' i hi⟩).elim

end NearCube
