-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeMark

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {C U E : Finset (Word m)} {v w : Word m} {c : Bool}
  {S A : Finset (Word (m+1))} {x y : Word (m+1)}

theorem missing_balls (hc : separated 3 C) (hu : ∀ v ∈ C, codeBall v ⊆ U)
    (B : Finset (Word m)) :
    (C.filter fun v => ¬ codeBall v ⊆ B).card ≤ (U \ B).card := by
  let M := C.filter fun v => ¬ codeBall v ⊆ B
  have hh (v) (hv : v ∈ M) : ∃ w, w ∈ codeBall v ∧ w ∉ B :=
    Finset.not_subset.mp (Finset.mem_filter.mp hv).2
  choose! f hf hg using hh
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro v hv
    exact Finset.mem_sdiff.mpr ⟨hu v (Finset.mem_filter.mp hv).1 (hf v hv),hg v hv⟩
  intro v hv w hw he
  exact code_disjoint hc (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hw).1
    (hf v hv) (he.symm ▸ hf w hw)

theorem joint_pair_loss (hc : separated 3 C) (hu : ∀ v ∈ C, codeBall v ⊆ U)
    (hE : E ⊆ U) (ha : A ⊆ pairLifts U E) (hs : separated 2 A) :
    A.card + C.card ≤ U.card + (fullPenalty (markedLifts C (pairLifts U E)) A).card := by
  let B := A.image dropBit
  let T := markedLifts C (pairLifts U E)
  have hsub : C.filter (fun v => codeBall v ⊆ B) ⊆ (fullPenalty T A).image dropBit := by
    intro v hv
    obtain ⟨hv,hh⟩ := Finset.mem_filter.mp hv
    exact mark_penalty ha hs hv hh
  have hp := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hmiss := missing_balls hc hu B
  have hb : B ⊆ U := drop_subset hE ha
  have he : B.card = A.card := Finset.card_image_of_injOn (drop_separated hs)
  have hle := Finset.card_le_card hb
  rw [Finset.card_sdiff_of_subset hb] at hmiss
  have hh := Finset.card_filter_add_card_filter_not (s := C) (fun v => codeBall v ⊆ B)
  change A.card + C.card ≤ U.card + (fullPenalty T A).card
  omega

theorem joint_value (hm : 3 ≤ m+1) (hc : separated 3 C) (hu : ∀ v ∈ C, codeBall v ⊆ U)
    (hE : E ⊆ U) :
    let S := pairLifts U E
    illuminationNumber (cutBody S (prescribedRadii (markedLifts C S))) + U.card =
      2^(m+1) + C.card := by
  let S := pairLifts U E
  let T := markedLifts C S
  let r := prescribedRadii T
  have hr : cutRadii S r := prescribed_cuts hm _ _
  have hsmall (v) (_ : v ∈ S) (i) : r v i < 1/2 :=
    (prescribed_small hm T v i).2.trans_lt (by norm_num)
  have hb : cutBad S r = T := mark_bad hm hc _
  have hp (A) (hs : separated 2 A) : cutPenalty S r A = (fullPenalty T A).card := by
    rw [cut_small_penalty (by omega) hsmall hs,hb]
  change illuminationNumber (cutBody S r) + U.card = _
  apply le_antisymm
  · have hs := lift_separated true U
    have hi := cuts_bound hm hr (show liftSet true U ⊆ S from Finset.subset_union_left) hs
    rw [hp _ hs,card_lift_set] at hi
    exact hi.trans (Nat.add_le_add (le_refl _) (mark_even_bound C S U))
  obtain ⟨A,hA,hs,hopt⟩ := cut_optimum hm hr
  rw [hp _ hs] at hopt
  have hh : A.card + C.card ≤ U.card + (fullPenalty T A).card := joint_pair_loss hc hu hE hA hs
  have hi := cuts_general hm hr
  omega

end NearCube
