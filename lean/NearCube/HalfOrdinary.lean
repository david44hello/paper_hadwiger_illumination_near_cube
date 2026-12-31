-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.HalfData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

theorem at_most_one_negative {x : Coords n} (hx : ∀ l, |x l| ≤ 1)
    {i : Fin n} (hf : skips x i) :
    ∀ j, j ≠ i → x j < 0 → ∀ l, l ≠ i → l ≠ j → 0.29 ≤ x l := by
  intro j hji hj l hli hlj
  let A : Finset (Fin n) := insert l (Finset.univ.filter fun k => x k < 0)
  have hlA : l ∈ A := by simp [A]
  have hjA : j ∈ A := by simp [A, hj]
  have hc : 2 ≤ (A.erase i).card := by
    exact Finset.one_lt_card.mpr
      ⟨l, Finset.mem_erase.mpr ⟨hli, hlA⟩,
       j, Finset.mem_erase.mpr ⟨hji, hjA⟩, hlj⟩
  have h := hf.2.2 A hc (1/2) (by norm_num)
  unfold overflow at h
  rw [Finset.sum_eq_single l] at h
  · simp only [basicSign, if_pos hlA] at h
    by_contra! hlt
    have hpos : (0 : ℝ) < 0.29 := by norm_num
    apply (not_lt_of_ge h)
    apply max_lt_iff.mpr
    refine ⟨?_, hpos⟩
    apply sub_lt_iff_lt_add.mpr
    apply abs_lt.mpr
    constructor
    · linarith only [(abs_le.mp (hx l)).1, hpos]
    · linarith only [hlt]
  · intro k _ hkl
    have hkA : k ∈ A ↔ x k < 0 := by
      simp [A, hkl]
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hx k)
    apply max_eq_right
    apply sub_nonpos.mpr
    rcases lt_or_ge (x k) 0 with hk | hk
    · simp only [basicSign, if_pos (hkA.mpr hk)]
      apply abs_le.mpr
      constructor <;> linarith only [hlo, hk]
    · simp only [basicSign, if_neg (mt hkA.mp (not_lt.mpr hk))]
      apply abs_le.mpr
      constructor <;> linarith only [hk, hhi]
  · simp

end NearCube
