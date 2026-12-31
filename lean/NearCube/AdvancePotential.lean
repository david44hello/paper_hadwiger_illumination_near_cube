-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.AdvanceEntry

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem potential_bounds (hr : 0 < r) (hx : x ∈ Q m) :
    0 ≤ potential r x ∧ potential r x ≤ m := by
  refine ⟨Finset.sum_nonneg fun _ _ => le_max_left _ _,?_⟩
  have he (i) : max 0 (|x i| - r/8) ≤ 1 :=
    max_le zero_le_one (by linarith [show |x i| ≤ 1 by simpa using hx i])
  simpa [potential] using Finset.sum_le_sum (s := Finset.univ) fun i _ => he i

theorem advance_potential (hN : 0 < N) (hr : 0 < r) (hr' : r ≤ 0.005)
    (ht : 0 ≤ t) (hu : t ≤ L)
    (hy : gridSafe r x Y (activeBits r x)) (hm : ∀ i, |x i| ≤ meshLevel (Y i))
    (hx : x ∈ Q m) (hh : manyBits r x) (hf : ¬fewMiddle r x) :
    let y := advance r x (sidePoint t Y)
    y ∈ Q m ∧ manyBits r y ∧ potential r y + stepDrop r L * m < potential r x := by
  let y := advance r x (sidePoint t Y)
  have hb := advance_entry hN hr ht hu hy hm
  have hl (i) : |y i| ≤ max (r/8) |x i| := (hb i).1
  refine ⟨?_,?_,?_⟩
  · intro i
    change |y i - 0| ≤ 1
    rw [sub_zero]
    exact (hl i).trans (max_le (by linarith) (by simpa using hx i))
  · have hs : activeBits r x ⊆ activeBits r y := fun i hi =>
      in_active.mpr ((hl i).trans (max_le (by linarith) (in_active.mp hi)))
    exact le_trans hh (Nat.cast_le.mpr (Finset.card_le_card hs))
  have hdec (i) : max 0 (|y i| - r/8) + (if i ∈ middleBits r x then bitDrop r L else 0)
      ≤ max 0 (|x i| - r/8) := by
    split
    · rename_i hi
      obtain ⟨h1,h2⟩ := (hb i).2 hi
      change r/8 ≤ |y i| at h1
      change |y i| + _ ≤ _ at h2
      rw [max_eq_right (sub_nonneg.mpr h1)]
      exact le_trans (by linarith : _ ≤ |x i| - r/8) (le_max_right _ _)
    rw [add_zero]
    refine max_le (le_max_left _ _) ?_
    rcases le_max_iff.mp (hl i) with h1|h1
    · exact (sub_nonpos.mpr h1).trans (le_max_left _ _)
    exact (sub_le_sub_right h1 _).trans (le_max_right _ _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hdec i
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at hsum
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul] at hsum
  apply lt_of_lt_of_le _ hsum
  apply add_lt_add_right
  have ht' := lt_of_not_ge hf
  have hp : 0 < bitDrop r L := by unfold bitDrop;positivity
  unfold stepDrop
  linarith [mul_lt_mul_of_pos_right ht' hp]

end NearCube
