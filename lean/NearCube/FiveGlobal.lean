-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FiveData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private lemma sum_off_diag_ones :
    (∑ i : Five, ∑ j : Five, if i = j then (0 : ℕ) else 1) = 20 := by
  have hrow : ∀ i : Five, (∑ j : Five, if i = j then (0 : ℕ) else 1) = 4 := by
    intro i
    calc
      (∑ j : Five, if i = j then (0 : ℕ) else 1)
          = (if i = i then (0 : ℕ) else 1) +
              ∑ j ∈ Finset.univ.erase i, if i = j then (0 : ℕ) else 1 :=
            (Finset.add_sum_erase Finset.univ (fun j => if i = j then (0 : ℕ) else 1)
              (Finset.mem_univ i)).symm
      _ = 0 + ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) := by
            rw [if_pos rfl]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            exact if_neg (Finset.ne_of_mem_erase hj).symm
      _ = 0 + (5 - 1) * 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      _ = 4 := by norm_num
  calc
    (∑ i : Five, ∑ j : Five, if i = j then (0 : ℕ) else 1)
        = ∑ _i : Five, (4 : ℕ) := Finset.sum_congr rfl fun i _ => hrow i
    _ = 5 * 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    _ = 20 := by norm_num

private lemma sum_flipAt (i : Five) (g : Word 5 → ℕ) :
    (∑ v : Word 5, g (flipAt v i)) = ∑ v : Word 5, g v := by
  let e : Word 5 ≃ Word 5 :=
    { toFun := fun v => flipAt v i
      invFun := fun v => flipAt v i
      left_inv := fun v => flip_twice v i
      right_inv := fun v => flip_twice v i }
  exact Equiv.sum_comp e g

private lemma sum_word_five_swap (f : Word 5 → Five → Five → ℕ) :
    (∑ v : Word 5, ∑ i : Five, ∑ j : Five, f v i j) =
      ∑ i : Five, ∑ j : Five, ∑ v : Word 5, f v i j :=
  calc
    (∑ v : Word 5, ∑ i : Five, ∑ j : Five, f v i j)
        = ∑ i : Five, ∑ v : Word 5, ∑ j : Five, f v i j := Finset.sum_comm
    _ = ∑ i : Five, ∑ j : Five, ∑ v : Word 5, f v i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma sum_shiftScore_eq_sum_shiftServed (D : Word 5 → Coords 5) :
    (∑ v : Word 5, shiftScore (D v)) =
      ∑ v : Word 5, ∑ i : Five, ∑ j : Five, if i = j then 0 else shiftServed D v i j := by
  have hL : ∀ v : Word 5, shiftScore (D v) =
      (∑ i : Five, ∑ j : Five, if i = j then 0 else nearTest (D v i) (D v j)) +
      (∑ i : Five, ∑ j : Five, if i = j then 0 else mixedTest (D v i) (D v j)) +
      (∑ i : Five, ∑ j : Five, if i = j then 0 else mixedTest (D v i) (D v j)) := by
    intro v
    unfold shiftScore
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp only [if_pos h, add_zero]
    · simp only [if_neg h]
      omega
  have hR : ∀ v : Word 5,
      (∑ i : Five, ∑ j : Five, if i = j then 0 else shiftServed D v i j) =
      (∑ i : Five, ∑ j : Five, if i = j then 0 else nearTest (D v i) (D v j)) +
      (∑ i : Five, ∑ j : Five,
        if i = j then 0 else mixedTest (D (flipAt v i) i) (D (flipAt v i) j)) +
      (∑ i : Five, ∑ j : Five,
        if i = j then 0 else mixedTest (D (flipAt v j) j) (D (flipAt v j) i)) := by
    intro v
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp only [if_pos h, add_zero]
    · simp only [if_neg h, shiftServed]
  have hM1 :
      (∑ v : Word 5, ∑ i : Five, ∑ j : Five,
        if i = j then 0 else mixedTest (D (flipAt v i) i) (D (flipAt v i) j)) =
      (∑ v : Word 5, ∑ i : Five, ∑ j : Five,
        if i = j then 0 else mixedTest (D v i) (D v j)) := by
    rw [sum_word_five_swap (fun v i j =>
          if i = j then 0 else mixedTest (D (flipAt v i) i) (D (flipAt v i) j)),
        sum_word_five_swap (fun v i j =>
          if i = j then 0 else mixedTest (D v i) (D v j))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp only [if_pos h]
    · simp only [if_neg h]
      exact sum_flipAt i (fun v => mixedTest (D v i) (D v j))
  have hM2a :
      (∑ v : Word 5, ∑ i : Five, ∑ j : Five,
        if i = j then 0 else mixedTest (D (flipAt v j) j) (D (flipAt v j) i)) =
      (∑ v : Word 5, ∑ i : Five, ∑ j : Five,
        if i = j then 0 else mixedTest (D v j) (D v i)) := by
    rw [sum_word_five_swap (fun v i j =>
          if i = j then 0 else mixedTest (D (flipAt v j) j) (D (flipAt v j) i)),
        sum_word_five_swap (fun v i j =>
          if i = j then 0 else mixedTest (D v j) (D v i))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp only [if_pos h]
    · simp only [if_neg h]
      exact sum_flipAt j (fun v => mixedTest (D v j) (D v i))
  have hM2b :
      (∑ v : Word 5, ∑ i : Five, ∑ j : Five,
        if i = j then 0 else mixedTest (D v j) (D v i)) =
      (∑ v : Word 5, ∑ i : Five, ∑ j : Five,
        if i = j then 0 else mixedTest (D v i) (D v j)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    calc
      (∑ i : Five, ∑ j : Five, if i = j then 0 else mixedTest (D v j) (D v i))
          = ∑ j : Five, ∑ i : Five, if i = j then 0 else mixedTest (D v j) (D v i) :=
            Finset.sum_comm
      _ = ∑ a : Five, ∑ b : Five, if a = b then 0 else mixedTest (D v a) (D v b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            by_cases h : a = b
            · rw [if_pos h.symm, if_pos h]
            · rw [if_neg (Ne.symm h), if_neg h]
  calc
    (∑ v : Word 5, shiftScore (D v))
        = (∑ v : Word 5, ∑ i : Five, ∑ j : Five, if i = j then 0 else nearTest (D v i) (D v j)) +
          (∑ v : Word 5, ∑ i : Five, ∑ j : Five, if i = j then 0 else mixedTest (D v i) (D v j)) +
          (∑ v : Word 5, ∑ i : Five, ∑ j : Five, if i = j then 0 else mixedTest (D v i) (D v j)) := by
            simp_rw [hL]
            simp only [Finset.sum_add_distrib]
    _ = (∑ v : Word 5, ∑ i : Five, ∑ j : Five, if i = j then 0 else nearTest (D v i) (D v j)) +
        (∑ v : Word 5, ∑ i : Five, ∑ j : Five,
          if i = j then 0 else mixedTest (D (flipAt v i) i) (D (flipAt v i) j)) +
        (∑ v : Word 5, ∑ i : Five, ∑ j : Five,
          if i = j then 0 else mixedTest (D (flipAt v j) j) (D (flipAt v j) i)) := by
            rw [hM1, hM2a, hM2b]
    _ = ∑ v : Word 5, ∑ i : Five, ∑ j : Five, if i = j then 0 else shiftServed D v i j := by
            simp_rw [hR]
            simp only [Finset.sum_add_distrib]

private lemma eq_of_sum_eq_of_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f g : ι → ℕ} (hle : ∀ x ∈ s, f x ≤ g x)
    (heq : ∑ x ∈ s, f x = ∑ x ∈ s, g x) :
    ∀ x ∈ s, f x = g x := by
  intro x hx
  have h1 : f x + ∑ y ∈ s.erase x, f y = ∑ y ∈ s, f y :=
    Finset.add_sum_erase s f hx
  have h2 : g x + ∑ y ∈ s.erase x, g y = ∑ y ∈ s, g y :=
    Finset.add_sum_erase s g hx
  have hrest : ∑ y ∈ s.erase x, f y ≤ ∑ y ∈ s.erase x, g y :=
    Finset.sum_le_sum fun y hy => hle y (Finset.mem_of_mem_erase hy)
  have hfx : f x ≤ g x := hle x hx
  omega

theorem five_global {D : Word 5 → Coords 5} (hl : ∀ v, shiftScore (D v) ≤ 20)
    (hc : ∀ v i j, i ≠ j → 1 ≤ shiftServed D v i j) :
    (∀ v, shiftScore (D v) = 20) ∧ ∀ v i j, i ≠ j → shiftServed D v i j = 1 := by
  have h_le_served : ∀ v : Word 5, ∀ i j : Five,
      (if i = j then (0 : ℕ) else 1) ≤ (if i = j then 0 else shiftServed D v i j) := by
    intro v i j
    by_cases h : i = j
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      exact hc v i j h
  have h_row_le : ∀ v : Word 5, ∀ i : Five,
      (∑ j : Five, if i = j then (0 : ℕ) else 1) ≤
      (∑ j : Five, if i = j then 0 else shiftServed D v i j) :=
    fun v i => Finset.sum_le_sum fun j _ => h_le_served v i j
  have h_vert_le : ∀ v : Word 5,
      (20 : ℕ) ≤ ∑ i : Five, ∑ j : Five, if i = j then 0 else shiftServed D v i j := by
    intro v
    rw [← sum_off_diag_ones]
    exact Finset.sum_le_sum fun i _ => h_row_le v i
  have h_sum_upper : (∑ v : Word 5, shiftScore (D v)) ≤ ∑ _v : Word 5, (20 : ℕ) :=
    Finset.sum_le_sum fun v _ => hl v
  have h_sum_lower : (∑ _v : Word 5, (20 : ℕ)) ≤
      ∑ v : Word 5, ∑ i : Five, ∑ j : Five, if i = j then 0 else shiftServed D v i j :=
    Finset.sum_le_sum fun v _ => h_vert_le v
  have h_sum_eq := sum_shiftScore_eq_sum_shiftServed D
  have h_score_sum_eq : (∑ v : Word 5, shiftScore (D v)) = ∑ _v : Word 5, (20 : ℕ) := by
    omega
  have h_served_sum_eq : (∑ _v : Word 5, (20 : ℕ)) =
      ∑ v : Word 5, ∑ i : Five, ∑ j : Five, if i = j then 0 else shiftServed D v i j := by
    omega
  refine ⟨?_, ?_⟩
  · intro v
    exact eq_of_sum_eq_of_le (fun u _ => hl u) h_score_sum_eq v (Finset.mem_univ v)
  · intro v i j hij
    have h_vert_eq :
        (20 : ℕ) = ∑ a : Five, ∑ b : Five, if a = b then 0 else shiftServed D v a b :=
      eq_of_sum_eq_of_le (fun u _ => h_vert_le u) h_served_sum_eq v (Finset.mem_univ v)
    rw [← sum_off_diag_ones] at h_vert_eq
    have h_row_eq :
        (∑ b : Five, if i = b then (0 : ℕ) else 1) =
        ∑ b : Five, if i = b then 0 else shiftServed D v i b :=
      eq_of_sum_eq_of_le (fun a _ => h_row_le v a) h_vert_eq i (Finset.mem_univ i)
    have h_entry_eq :
        (if i = j then (0 : ℕ) else 1) = (if i = j then 0 else shiftServed D v i j) :=
      eq_of_sum_eq_of_le (fun b _ => h_le_served v i b) h_row_eq j (Finset.mem_univ j)
    rw [if_neg hij, if_neg hij] at h_entry_eq
    exact h_entry_eq.symm

end NearCube
