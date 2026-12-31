-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionForced

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem partner_upper (hn : 3 ≤ n) (c : Word n) (i : Fin n) :
    cutPenalty (doubleSet i (flipSet c)) (prescribedRadii (partners c i)) (flipSet c) ≤ 1 := by
  rw [cutPenalty,no_prescribed_pair hn,Finset.card_empty,Nat.add_zero]
  apply le_trans (Finset.card_le_card (Finset.filter_subset _ _))
  rw [partner_bad hn]
  refine Finset.card_le_one.mpr ?_
  have hh (v) (h : v ∈ partners c i \ flipSet c) : v = c := by
    obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp h
    rcases Finset.mem_insert.mp hv with he|he
    · exact he
    rw [Finset.mem_singleton.mp he] at hn
    exact (hn (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim
  exact fun u hu v hv => (hh _ hu).trans (hh _ hv).symm

theorem transition_endpoint (hn : 3 ≤ n) (c : Word n) (i : Fin n) :
    deficit (cutBody (doubleSet i (flipSet c)) (prescribedRadii (partners c i))) = n-1 := by
  let S := doubleSet i (flipSet c)
  let r := prescribedRadii (partners c i)
  have hr : cutRadii S r := prescribed_cuts hn S _
  have hl := cuts_bound hn hr (show flipSet c ⊆ S from Finset.subset_union_left) (flip_center_sep c)
  rw [flip_center_card] at hl
  have hcost : cutPenalty S r (flipSet c) ≤ 1 := partner_upper hn c i
  have heq := cuts_general hn hr
  obtain ⟨A,hA,ha,hh⟩ := cut_optimum hn hr
  have hu := (double_limit (flip_center_sep c) hA ha).1
  rw [flip_center_card] at hu
  have hp : n ≤ A.card → 1 ≤ cutPenalty S r A := partner_forced hn hA ha
  change 2^n - illuminationNumber (cutBody S r) = _
  omega

theorem transition_examples (hn : 3 ≤ n) (hk : k ≤ n-1) :
    ∃ S T : Finset (Word n), S.card = transitionMax n k ∧
      deficit (cutBody S (prescribedRadii T)) = k := by
  let c : Word n := fun _ => false
  let i : Fin n := ⟨0,by omega⟩
  unfold transitionMax
  split
  · rename_i he
    exact ⟨doubleSet i (flipSet c),partners c i,by rw [double_size (flip_center_sep c),
      flip_center_card],(transition_endpoint hn c i).trans he.symm⟩
  obtain ⟨X,hX,he⟩ := Finset.exists_subset_card_eq (show k ≤ (flipSet c).card by
    rw [flip_center_card]; omega)
  have hs : separated 2 X := fun v hv w hw => flip_center_sep c v (hX hv) w (hX hw)
  exact ⟨doubleSet i X,∅,by rw [double_size hs,he],(transition_plain hn hs i).trans he⟩

end NearCube
