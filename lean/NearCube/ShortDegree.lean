-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortCube

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

theorem short_unique (hd : separated 5 D) {x y : Word m}
    (hx : x ∈ D) (hy : y ∈ D) (h1 : hammingDist v x ≤ 2) (h2 : hammingDist v y ≤ 2) :
    x = y := by
  by_contra hn
  have h := hd x hx y hy hn
  have hh := hammingDist_triangle x v y
  rw [hammingDist_comm x v] at hh
  omega

theorem short_neighbor (hd : separated 5 D) : oneNeighbor D := by
  intro v i j hi hj
  exact flip_bit_inj v (short_unique hd hi hj (v := v) (by rw [hamming_flip]; decide)
    (by rw [hamming_flip]; decide))

theorem reserved_dist (h : flipAt (flipAt v i) j ∈ D) :
    ∃ w ∈ D, hammingDist v w ≤ 2 ∧ flipAt v i ∈ flipSet w := by
  refine ⟨_,h,?_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,flip_twice _ _⟩⟩
  exact (hammingDist_triangle v (flipAt v i) _).trans (by rw [hamming_flip,hamming_flip])

theorem free_degree (hd : separated 5 D) (hv : v ∉ D) (H : Finset (Fin m)) :
    faceDegree H (neighborsOf D) v ≤ 2 := by
  let A := H.filter fun i => flipAt v i ∈ neighborsOf D
  change A.card ≤ 2
  by_cases h : A.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp h]
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := in_neighbors.mp (Finset.mem_filter.mp hi).2
  obtain ⟨w,hw,hdw,_⟩ := reserved_dist hj
  have hs : A.image (flipAt v) ⊆ flipSet v ∩ flipSet w := by
    intro u hu
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨l,hl⟩ := in_neighbors.mp (Finset.mem_filter.mp hk).2
    obtain ⟨x,hx,hdx,hmem⟩ := reserved_dist hl
    rw [short_unique hd hx hw hdx hdw] at hmem
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),hmem⟩
  have ht := (Finset.card_le_card hs).trans (flip_two v w (by rintro rfl; contradiction))
  rwa [Finset.card_image_of_injective _ (flip_bit_inj v)] at ht

theorem reserved_free (hd : separated 5 D) (hv : v ∈ freeCube b H)
    (hi : flipAt v i ∈ D) (hj : j ∈ H) (hne : j ≠ i) :
    flipAt v j ∈ freeWords (freeCube b H) D := by
  refine Finset.mem_sdiff.mpr ⟨free_flip hv hj,?_⟩
  intro hh
  rcases Finset.mem_union.mp hh with h|h
  · exact hne (short_neighbor hd v j i h hi)
  obtain ⟨k,hk⟩ := in_neighbors.mp h
  have hl : hammingDist v (flipAt (flipAt v j) k) ≤ 2 :=
    (hammingDist_triangle v (flipAt v j) _).trans (by rw [hamming_flip,hamming_flip])
  have he := short_unique hd hk hi hl (by rw [hamming_flip]; decide)
  have hp := congrArg oddWord he
  simp only [odd_flip,Bool.not_not] at hp
  cases h : oddWord v <;> simp [h] at hp

theorem reserved_degree (hd : separated 5 D) (hv : v ∈ freeCube b H)
    (h : v ∈ neighborsOf D) : H.card-1 ≤ faceDegree H (freeWords (freeCube b H) D) v := by
  obtain ⟨i,hi⟩ := in_neighbors.mp h
  have hs : H.erase i ⊆ H.filter (fun j => flipAt v j ∈ freeWords (freeCube b H) D) := by
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_filter.mpr ⟨hj,reserved_free hd hv hi hj hne⟩
  exact Finset.pred_card_le_card_erase.trans (Finset.card_le_card hs)

end NearCube
