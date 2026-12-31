-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EqualData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {H : Finset (Fin m)} {y : Euc m} {b v : Word m}
  {u : Coords m} {a : Word m → Coords m}

private lemma choice_diagonal (w : Word m) (i : Fin m) :
    diagonal w i = -(if w i then (1 : ℝ) else -1) := by
  rfl

private lemma choice_flip_same (w : Word m) (i : Fin m) :
    diagonal (flipAt w i) i = -diagonal w i := by
  cases hw : w i <;> simp [choice_diagonal, flipAt, hw]

private lemma choice_flip_other (w : Word m) {i j : Fin m} (hji : j ≠ i) :
    diagonal (flipAt w i) j = diagonal w j := by
  simp [choice_diagonal, flipAt, hji]

theorem choice_parity_flip (w : Word m) (i : Fin m) :
    paritySign (flipAt w i) = -paritySign w := by
  have hrest :
      (∏ j ∈ Finset.univ.erase i, diagonal (flipAt w i) j) =
        ∏ j ∈ Finset.univ.erase i, diagonal w j := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    exact choice_flip_other w (Finset.mem_erase.mp hj).1
  unfold paritySign
  rw [← Finset.mul_prod_erase _ (fun j => diagonal (flipAt w i) j)
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => diagonal w j)
        (Finset.mem_univ i),
      hrest, choice_flip_same, neg_mul]

private lemma choice_wrong_parity (w : Word m) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (hne : paritySign w ≠ s) :
    -paritySign w = s := by
  have hw : paritySign w * paritySign w = 1 := by
    unfold paritySign
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rcases diagonal_entry w i with hi | hi <;> simp [hi]
  have hs' : s * s = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  have hzero : (paritySign w - s) * (paritySign w + s) = 0 := by
    calc
      _ = paritySign w * paritySign w - s * s := by ring
      _ = 0 := by rw [hw, hs', sub_self]
  have hsum := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
  linarith only [hsum]

private lemma choice_flip_nonneg (hH : 2 ≤ H.card) (w : Word m) (e : Coords m)
    (halign : ∀ j ∈ H, diagonal w j * e j = |e j|) :
    ∃ i ∈ H, 0 ≤ ∑ j ∈ H, diagonal (flipAt w i) j * e j := by
  have hne : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, hmin⟩ := H.exists_min_image (fun j => |e j|) hne
  refine ⟨i, hi, ?_⟩
  have hmore : (H.erase i).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨j, hj⟩ := hmore
  have hbound : |e i| ≤ ∑ l ∈ H.erase i, |e l| := by
    calc
      |e i| ≤ |e j| := hmin j (Finset.mem_erase.mp hj).2
      _ ≤ ∑ l ∈ H.erase i, |e l| := by
        rw [← Finset.add_sum_erase _ (fun l => |e l|) hj]
        exact le_add_of_nonneg_right
          (Finset.sum_nonneg fun l _ => abs_nonneg (e l))
  have hrest :
      (∑ l ∈ H.erase i, diagonal (flipAt w i) l * e l) =
        ∑ l ∈ H.erase i, |e l| := by
    refine Finset.sum_congr rfl ?_
    intro l hl
    obtain ⟨hli, hlH⟩ := Finset.mem_erase.mp hl
    rw [choice_flip_other w hli, halign l hlH]
  rw [← Finset.add_sum_erase H (fun l => diagonal (flipAt w i) l * e l) hi,
      hrest, choice_flip_same, neg_mul, halign i hi]
  linarith only [hbound]

theorem parity_choice (hH : 2 ≤ H.card) (b : Word m) (e : Coords m) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    ∃ v, outerMatch H b v ∧ paritySign v = s ∧ 0 ≤ ∑ i ∈ H, diagonal v i * e i := by
  let w : Word m := fun i => if i ∈ H then decide (e i < 0) else b i
  have hmatch : outerMatch H b w := by
    intro j hj
    simp [w, hj]
  have halign : ∀ j ∈ H, diagonal w j * e j = |e j| := by
    intro j hj
    by_cases h : e j < 0
    · simp [choice_diagonal, w, hj, h, abs_of_neg h]
    · simp [choice_diagonal, w, hj, h, abs_of_nonneg (le_of_not_gt h)]
  by_cases hp : paritySign w = s
  · refine ⟨w, hmatch, hp, ?_⟩
    apply Finset.sum_nonneg
    intro j hj
    rw [halign j hj]
    exact abs_nonneg _
  · obtain ⟨i, hi, hsum⟩ := choice_flip_nonneg hH w e halign
    refine ⟨flipAt w i, ?_, ?_, hsum⟩
    · intro j hj
      have hji : j ≠ i := by
        rintro rfl
        exact hj hi
      simpa only [flipAt, Function.update_of_ne hji] using hmatch j hj
    · rw [choice_parity_flip]
      exact choice_wrong_parity w s hs hp

end NearCube
