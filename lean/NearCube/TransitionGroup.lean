-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionContact
public import NearCube.TransitionOptimal

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

def groupBlocks (c : Word n) (B : Finset (Word n)) (i : Fin n) (J : Finset (Fin n)) :=
  (B \ flipSet c).filter fun v => 2 < hammingDist v c ∧
    ∃ j ∈ J, v ∈ flipSet (flipAt (flipAt c i) j)

theorem group_charge (h : CenterChoice S B c m) (hc : crowded S k m)
    (hn : 2*m+2 ≤ n) (hk : k < n) (he : B.card = k+1)
    (hi : flipAt c i ∈ B) {J : Finset (Fin n)} (hj : ∀ j ∈ J, flipAt c j ∉ B)
    (hall : ∀ j ∈ J, flipAt (flipAt c i) j ∈ S) :
    J.card ≤ (groupBlocks c B i J).card := by
  let X := J.image (flipAt (flipAt c i))
  have hu (j) (h' : j ∈ J) : i ≠ j := by rintro rfl; exact hj i h' hi
  have hx : X ⊆ S := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact hall j hj
  have h2 (x) (hx : x ∈ X) : hammingDist x c = 2 := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact flip_second c (hu j hj)
  have hd : Disjoint X B := by
    apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact independent_flip h.sep hi j
  have hh : X.card = J.card := Finset.card_image_of_injective _ (flip_bit_inj _)
  rw [← hh]
  apply optimal_charge h hc hn hk he hx (layer_two_sep h2) hd
    (fun x hx => by rw [flip_exact_one,h2 x hx]; decide) hi (flip_in_set c i) (Finset.filter_subset _ _)
  intro x hx l hl
  have h' := h2 x hx
  obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hx
  set v := flipAt (flipAt (flipAt c i) j) l
  have hv : v ∈ flipSet (flipAt (flipAt c i) j) := flip_in_set _ _
  by_cases hleaf : v ∈ flipSet c
  · obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hleaf
    have hi' := leaf_contact (hu j hj') (show flipAt c p ∈ flipSet (flipAt (flipAt c i) j) by rwa [hp])
    rcases hi' with rfl|rfl
    · exact Or.inl hp.symm
    exact (hj _ hj' (by rw [hp]; exact hl)).elim
  have heq : flipAt v l = flipAt (flipAt c i) j := flip_twice _ _
  have ht := (flip_triple (i := l) hleaf (by rw [heq]; exact h')).2
  exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hl,hleaf⟩,by omega,j,hj',hv⟩)

end NearCube
