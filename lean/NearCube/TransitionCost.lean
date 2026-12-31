-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionPair
public import NearCube.PatchData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem no_prescribed_pair (hn : 3 ≤ n) (S T A : Finset (Word n)) :
    cutPairs S (prescribedRadii T) A = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  obtain ⟨v,hv,he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  have h := (Finset.mem_filter.mp hi).2.1.2.2
  linarith [(prescribed_small hn T v i).2,(prescribed_small hn T (flipAt v i) i).2]

theorem transition_plain (hn : 3 ≤ n) (hX : separated 2 X) (i : Fin n) :
    deficit (cutBody (doubleSet i X) (prescribedRadii ∅)) = X.card := by
  let S := doubleSet i X
  let r := prescribedRadii (∅ : Finset (Word n))
  have hr : cutRadii S r := prescribed_cuts hn S _
  have hb : cutBad S r = ∅ :=
    prescribe_bad hn (by simp) (by simp [oneNeighbor])
  have he : cutPenalty S r X = 0 := by
    rw [cutPenalty,no_prescribed_pair hn]
    simp [cutForced,hb]
  have hl := cuts_bound hn hr (show X ⊆ S from Finset.subset_union_left) hX
  have heq := cuts_general hn hr
  obtain ⟨A,hA,ha,hh⟩ := cut_optimum hn hr
  have hu := (double_limit hX hA ha).1
  change 2^n - illuminationNumber (cutBody S r) = _
  omega

def partners (c : Word n) (i : Fin n) : Finset (Word n) := {c, flipAt c i}

theorem partner_bad (hn : 3 ≤ n) (c : Word n) (i : Fin n) :
    cutBad (doubleSet i (flipSet c)) (prescribedRadii (partners c i)) = partners c i := by
  rw [double_flip_set]
  apply prescribe_bad hn
  · intro v hv j
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [Finset.mem_singleton.mp h]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  intro v j k hj hk
  apply flip_bit_inj v
  have h := (odd_flip v j).trans (odd_flip v k).symm
  simp only [partners,Finset.mem_insert,Finset.mem_singleton] at hj hk
  rcases hj with hj|hj <;> rcases hk with hk|hk <;> simp only [hj,hk] at h ⊢ <;>
    cases hh : oddWord c <;> simp [hh] at h

end NearCube
