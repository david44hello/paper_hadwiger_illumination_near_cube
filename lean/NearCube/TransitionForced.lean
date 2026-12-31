-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionCost

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem force_at_centers (hc : c ∈ A) (ha : separated 2 A)
    (hs : A ⊆ flipSet c ∪ flipSet w) (hh : n ≤ A.card) :
    flipSet w ⊆ A := by
  have he : A ⊆ flipSet w := by
    intro u hu
    rcases Finset.mem_union.mp (hs hu) with h|h
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact (independent_flip ha hc j hu).elim
    exact h
  exact (Finset.eq_of_subset_of_card_le he ((flip_center_card w).le.trans hh)).symm.subset

theorem force_other (ha : separated 2 A) (hc : c ∈ A)
    (h : flipSet (flipAt c i) ⊆ A) {r : Word n → Coords n}
    (hb : flipAt c i ∈ cutBad S r) :
    1 ≤ cutPenalty S r A := by
  have he : cutFree r A (flipAt c i) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    exact (Finset.mem_filter.mp hj).2.1
      (h (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hm : flipAt c i ∈ cutForced S r A :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb,independent_flip ha hc i⟩,he⟩
  exact le_trans (Finset.card_pos.mpr ⟨_,hm⟩) (Nat.le_add_right _ _)

theorem partner_forced (hn : 3 ≤ n) (hA : A ⊆ doubleSet i (flipSet c))
    (ha : separated 2 A) (hh : n ≤ A.card) :
    1 ≤ cutPenalty (doubleSet i (flipSet c)) (prescribedRadii (partners c i)) A := by
  have h := (double_limit (flip_center_sep c) hA ha).2 ((flip_center_card c).le.trans hh)
  have hc : flipAt c i ∈ doubleSet i A := by
    rw [h]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [double_flip_set] at hA
  rcases Finset.mem_union.mp hc with h'|h'
  · have hsub := force_at_centers h' ha (by rw [Finset.union_comm]; exact hA :
        A ⊆ flipSet (flipAt c i) ∪ flipSet c) hh
    apply force_other (i := i) ha h'
    · rwa [flip_twice]
    rw [partner_bad hn,flip_twice]
    exact Finset.mem_insert_self _ _
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp h'
  have he' := (bitFlip i).injective (show bitFlip i u = bitFlip i c from he)
  subst u
  apply force_other (i := i) ha hu (force_at_centers hu ha hA hh)
  rw [partner_bad hn]
  simp [partners]

end NearCube
