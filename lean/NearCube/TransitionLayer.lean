-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionPair
public import NearCube.CodeLift

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem flip_exact_one : v ∈ flipSet c ↔ hammingDist v c = 1 := by
  constructor
  · intro hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    rw [hammingDist_comm,hamming_flip]
  intro h
  rw [hammingDist_comm] at h
  have hh := (in_code_ball.mpr h.le)
  rw [code_ball_form,Finset.mem_insert] at hh
  exact hh.resolve_left (by intro he; rw [he,hammingDist_self] at h; omega)

theorem flip_reverse (h : v ∈ flipSet c) : c ∈ flipSet v := by
  rw [flip_exact_one,hammingDist_comm]
  exact flip_exact_one.mp h

theorem flip_in_set (v : Word n) (i : Fin n) : flipAt v i ∈ flipSet v :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem flip_growth (h : v i = c i) : hammingDist (flipAt v i) c = hammingDist v c + 1 := by
  have hi : flipAt v i i ≠ c i := by simp [flipAt,h]
  rw [← hamming_erase hi,flip_twice]

theorem flip_second (c : Word n) (hne : i ≠ j) :
    hammingDist (flipAt (flipAt c i) j) c = 2 := by
  rw [flip_growth (by simp [flipAt,hne.symm]),hammingDist_comm,hamming_flip]

theorem flip_triple (hv : v ∉ flipSet c) (hx : hammingDist (flipAt v i) c = 2) :
    v i ≠ c i ∧ hammingDist v c = 3 := by
  rw [flip_exact_one] at hv
  have h : v i ≠ c i := by
    intro he
    have := flip_growth he
    omega
  exact ⟨h,by have := hamming_erase h; omega⟩

theorem triple_coverage (hv : v ∉ flipSet c) :
    ((flipSet v).filter fun x => hammingDist x c = 2).card ≤ 3 := by
  by_cases h : hammingDist v c = 3
  · let U := Finset.univ.filter fun k => v k ≠ c k
    have hu : U.card = 3 := h
    have hs : ((flipSet v).filter fun x => hammingDist x c = 2) ⊆ U.image (flipAt v) := by
      intro x hx
      obtain ⟨hx,hd⟩ := Finset.mem_filter.mp hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,(flip_triple hv hd).1⟩,rfl⟩
    exact ((Finset.card_le_card hs).trans Finset.card_image_le).trans hu.le
  have he : ((flipSet v).filter fun x => hammingDist x c = 2) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,hd⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact h (flip_triple hv hd).2
  simp [he]

theorem layer_two_sep (hd : ∀ x ∈ A, hammingDist x c = 2) : separated 2 A := by
  apply separated_flips
  intro x hx i hi
  have he := hd x hx
  have hf := hd _ hi
  have hv : x ∉ flipSet c := by rw [flip_exact_one,he]; decide
  have := (flip_triple hv hf).2
  omega

theorem join_sep (ha : separated 2 A) (hb : separated 2 B)
    (h : ∀ v ∈ A, ∀ i, flipAt v i ∉ B) : separated 2 (A ∪ B) := by
  apply separated_flips
  intro v hv i hi
  rcases Finset.mem_union.mp hv with hv|hv <;> rcases Finset.mem_union.mp hi with hi|hi
  · exact independent_flip ha hv i hi
  · exact h v hv i hi
  · exact h _ hi i (by rwa [flip_twice])
  exact independent_flip hb hv i hi

theorem sub_sep (ha : separated 2 A) (h : B ⊆ A) : separated 2 B :=
  fun v hv w hw => ha v (h hv) w (h hw)

end NearCube
