-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ParityChoice
public import NearCube.EdgeLower
public import NearCube.OpenGraph

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S U R T A : Finset (Word m)} {v w : Word m} {i j : Fin m} {c : Bool}

def neighborsOf (U : Finset (Word m)) : Finset (Word m) :=
  Finset.univ.filter fun v => ∃ i, flipAt v i ∈ U

def nearBits (v : Word m) (R : Finset (Word m)) : Finset (Fin m) :=
  Finset.univ.filter fun i => flipAt v i ∈ R

def bitFlip (i : Fin m) : Equiv.Perm (Word m) :=
  ⟨fun w => flipAt w i, fun w => flipAt w i, fun w => flip_twice w i,fun w => flip_twice w i⟩

theorem bit_flip_inj (i : Fin m) : Function.Injective (fun v : Word m => flipAt v i) :=
  (bitFlip i).injective

theorem flip_bit_inj (v : Word m) : Function.Injective (flipAt v) := by
  intro i j he
  by_contra hn
  have hh := congrFun he i
  cases hv : v i <;> simp [flipAt,hv,hn] at hh

theorem sign_cases (v : Word m) : paritySign v = 1 ∨ paritySign v = -1 := by
  have h : paritySign v * paritySign v = 1 := by
    rw [paritySign,← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rcases diagonal_entry v i with hh|hh <;> simp [hh]
  exact sq_eq_one_iff.mp (by rw [sq,h])

@[simp] theorem odd_flip (v : Word m) (i : Fin m) :
    oddWord (flipAt v i) = !oddWord v := by
  rcases sign_cases v with h|h <;> norm_num [oddWord,choice_parity_flip,h]

@[simp] theorem in_color : v ∈ colorClass m c ↔ oddWord v = c := by
  simp [colorClass]

@[simp] theorem in_parity : v ∈ byParity T c ↔ v ∈ T ∧ oddWord v = c := by
  simp [byParity]

@[simp] theorem in_neighbors : v ∈ neighborsOf U ↔ ∃ i, flipAt v i ∈ U := by
  simp [neighborsOf]

theorem neighbors_mem (hv : v ∈ U) (i : Fin m) : flipAt v i ∈ neighborsOf U :=
  in_neighbors.mpr ⟨i,by rw [flip_twice]; exact hv⟩

theorem color_neighbors (h : U ⊆ colorClass m c) : neighborsOf U ⊆ colorClass m (!c) := by
  intro v hv
  obtain ⟨i,hi⟩ := in_neighbors.mp hv
  have hh := in_color.mp (h hi)
  rw [odd_flip] at hh
  exact in_color.mpr (by rw [← hh]; simp)

theorem parity_partition (T : Finset (Word m)) (c : Bool) :
    (byParity T c).card + (byParity T (!c)).card = T.card := by
  have he : byParity T c ∪ byParity T (!c) = T := by
    ext v
    cases h : oddWord v <;> cases c <;> simp [h]
  have hd : Disjoint (byParity T c) (byParity T (!c)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    have h := (in_parity.mp hv).2.symm.trans (in_parity.mp hv').2
    cases c <;> simp at h
  rw [← Finset.card_union_of_disjoint hd,he]

theorem color_card (hm : 1 ≤ m) (c : Bool) : (colorClass m c).card = 2^(m-1) := by
  let i : Fin m := ⟨0,hm⟩
  have he : (colorClass m c).image (fun v => flipAt v i) = colorClass m (!c) := by
    ext v
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      simp [in_color.mp hw]
    intro hv
    exact Finset.mem_image.mpr ⟨flipAt v i,by simp [in_color.mp hv],flip_twice _ _⟩
  have hh := parity_partition (Finset.univ : Finset (Word m)) c
  simp only [byParity,Finset.univ_inter,← he,Finset.card_image_of_injective _ (bit_flip_inj i),
    Finset.card_univ] at hh
  have hu : Fintype.card (Word m) = 2^m := by simp [Word]
  have hpow : (2:ℕ)^m = 2 * 2^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm]
  omega

theorem separated_flips (h : ∀ v ∈ A, ∀ i, flipAt v i ∉ A) : separated 2 A := by
  intro v hv w hw hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact two_le_hamming_of_edge (a := flipAt v i) hi (fun j hj => by simp [flipAt,hj])
    (fun he => h v hv i (he.symm ▸ hv)) (fun he => h v hv i (he.symm ▸ hw))

theorem color_separated (c : Bool) : separated 2 (colorClass m c) := by
  apply separated_flips
  intro v hv i
  cases c <;> simp [in_color.mp hv]

end NearCube
