-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortDegree

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

theorem reserved_counts (hd : separated 5 D) (b : Word m) (H : Finset (Fin m)) :
    let C := freeCube b H
    let E := C ∩ neighborsOf D
    let L := freeWords C D
    C.card ≤ (C ∩ D).card + E.card + L.card ∧
    (C ∩ D).card * H.card ≤ E.card ∧
    E.card * (H.card-1) ≤ L.card * 2 := by
  let C := freeCube b H
  let E := C ∩ neighborsOf D
  let L := freeWords C D
  have h1 (v) (hv : v ∈ C ∩ D) : H.card = faceDegree H E v := by
    have he : H.filter (fun i => flipAt v i ∈ E) = H := by
      apply Finset.filter_true_of_mem
      intro i hi
      exact Finset.mem_inter.mpr ⟨free_flip (Finset.mem_inter.mp hv).1 hi,
        neighbors_mem (Finset.mem_inter.mp hv).2 i⟩
    rw [faceDegree,he]
  have h2 (v) (_ : v ∈ E) : faceDegree H (C ∩ D) v ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact short_neighbor hd v i j (Finset.mem_inter.mp (Finset.mem_filter.mp hi).2).2
      (Finset.mem_inter.mp (Finset.mem_filter.mp hj).2).2
  have h3 (v) (hv : v ∈ E) : H.card-1 ≤ faceDegree H L v :=
    reserved_degree hd (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
  have h4 (v) (hv : v ∈ L) : faceDegree H E v ≤ 2 := by
    have hn : v ∉ D := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ h)
    refine le_trans ?_ (free_degree hd hn H)
    exact Finset.card_le_card fun _ h => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h).1,(Finset.mem_inter.mp (Finset.mem_filter.mp h).2).2⟩
  change C.card ≤ (C ∩ D).card + E.card + L.card ∧
    (C ∩ D).card * H.card ≤ E.card ∧ E.card * (H.card-1) ≤ L.card * 2
  refine ⟨?_,?_,?_⟩
  · have hh := Finset.card_inter_add_card_sdiff C (D ∪ neighborsOf D)
    rw [Finset.inter_union_distrib_left] at hh
    have hu := Finset.card_union_le (C ∩ D) E
    exact hh.ge.trans (Nat.add_le_add hu (le_refl _))
  · have he := Finset.sum_le_sum h2
    rw [face_double_count,← Finset.sum_congr rfl h1,Finset.sum_const,smul_eq_mul] at he
    simpa using he
  have hle := Finset.sum_le_sum h3
  rw [face_double_count] at hle
  have he := hle.trans (Finset.sum_le_sum h4)
  rwa [Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul] at he

theorem reserve_half (hd : separated 5 D) (b : Word m) (hh : 4 ≤ H.card) :
    2^H.card ≤ 2 * (freeWords (freeCube b H) D).card := by
  obtain ⟨h1,h2,h3⟩ := reserved_counts hd b H
  have h4 := (Nat.mul_le_mul_left _ hh).trans h2
  have h5 := (Nat.mul_le_mul_left _ (show 3 ≤ H.card-1 by omega)).trans h3
  rw [free_cube_card] at h1
  omega

theorem reserve_full (hd : separated 5 D) (b : Word m) (hh : 14 ≤ H.card) :
    91 * 2^H.card ≤ 106 * (freeWords (freeCube b H) D).card := by
  obtain ⟨h1,h2,h3⟩ := reserved_counts hd b H
  have h4 := (Nat.mul_le_mul_left _ hh).trans h2
  have h5 := (Nat.mul_le_mul_left _ (show 13 ≤ H.card-1 by omega)).trans h3
  rw [free_cube_card] at h1
  omega

end NearCube
