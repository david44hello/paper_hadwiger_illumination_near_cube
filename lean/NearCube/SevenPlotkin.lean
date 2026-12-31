-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SevenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {X Y Z U V W T : Finset (Word 7)} {x y z w h : Word 7}

local infixl:65 " ⊕₇ " => wordShift

def farSeven (X : Finset (Word 7)) :=
  X.filter fun x => ∃ y ∈ X, 6 ≤ hammingDist x y

theorem seven_per_bit (X : Finset (Word 7)) (i : Fin 7) :
    (∑ x ∈ X, ∑ y ∈ X, if x i ≠ y i then 1 else 0) ≤ X.card^2/2 := by
  let a := (X.filter fun x => x i = true).card
  let b := (X.filter fun x => ¬ x i = true).card
  have he : a+b = X.card := Finset.card_filter_add_card_filter_not _
  have hs (x : Word 7) :
      (∑ y ∈ X, if x i ≠ y i then 1 else 0) =
      (if x i = true then b else 0) + (if ¬ x i = true then a else 0) := by
    rw [← Finset.sum_filter]
    cases hx : x i <;> simp [a,b,hx]
  simp_rw [hs]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul]
  change a*b+b*a ≤ X.card^2/2
  rw [← he,Nat.le_div_iff_mul_le (by omega)]
  have hq : 4*a*b ≤ (a+b)^2 := by
    have h : (4:ℤ)*a*b ≤ (a+b:ℤ)^2 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
    exact_mod_cast h
  nlinarith

theorem seven_plotkin (X : Finset (Word 7)) :
    (∑ x ∈ X, ∑ y ∈ X, hammingDist x y) ≤ 7*(X.card^2/2) := by
  have h (x y : Word 7) : hammingDist x y = ∑ i, if x i ≠ y i then 1 else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const]; simp [hammingDist]
  simp_rw [h]
  conv_lhs =>
    enter [2,x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => seven_per_bit X i)

theorem seven_row_lower (hs : separated 4 X) (hx : x ∈ X) :
    4*(X.card-1) + (if x ∈ farSeven X then 2 else 0) ≤ ∑ y ∈ X, hammingDist x y := by
  have h0 : (∑ _y ∈ X.erase x, 4) = 4*(X.card-1) := by
    rw [Finset.sum_const,Finset.card_erase_of_mem hx,smul_eq_mul,mul_comm]
  rw [← h0,← Finset.add_sum_erase _ _ hx,hammingDist_self,zero_add]
  have h (y) (hy : y ∈ X.erase x) := hs x hx y (Finset.mem_erase.mp hy).2
    (Ne.symm (Finset.mem_erase.mp hy).1)
  split
  · rename_i hh
    obtain ⟨y,hy,hd⟩ := (Finset.mem_filter.mp hh).2
    have hn : y ≠ x := by rintro rfl; simp at hd
    have he := Finset.mem_erase.mpr ⟨hn,hy⟩
    rw [← Finset.add_sum_erase _ _ he,← Finset.add_sum_erase (f := fun z => hammingDist x z) _ he]
    have ht : (∑ _z ∈ (X.erase x).erase y,4) ≤ ∑ z ∈ (X.erase x).erase y, hammingDist x z :=
      Finset.sum_le_sum fun z hz => h z (Finset.mem_erase.mp hz).2
    rw [add_right_comm]
    exact Nat.add_le_add hd ht
  rw [add_zero]
  exact Finset.sum_le_sum h

theorem seven_budget (hs : separated 4 X) :
    X.card * (4*(X.card-1)) + (farSeven X).card*2 ≤ 7*(X.card^2/2) := by
  have hh := (Finset.sum_le_sum (fun x hx => seven_row_lower hs hx)).trans (seven_plotkin X)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul] at hh
  have he : X.filter (fun x => x ∈ farSeven X) = farSeven X := by
    ext x; simp [farSeven]
  rwa [he] at hh

theorem seven_size_bound (hs : separated 4 X) : X.card ≤ 8 := by
  have h := seven_budget hs
  by_contra! hn
  have he : X.card * (4*(X.card-1)) + 4*X.card = 4*X.card^2 := by
    rw [mul_comm 4 X.card,← Nat.mul_add,← Nat.mul_succ,show (X.card-1).succ = X.card by omega]
    ring
  nlinarith [Nat.div_mul_le_self (X.card^2) 2]

end NearCube
