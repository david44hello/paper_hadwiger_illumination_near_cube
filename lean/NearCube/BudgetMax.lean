-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.EdgeChoice

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem budget_max (P : Representatives K r) (i : Fin n)
    (hK : K ⊆ Q n) (hr : 2/3 ≤ r) (hr' : r < 1)
    (bad : ∃ w, 1-r ≤ P.dep i w) :
    ∃ w, P.tested i w ∧ P.margin i w = 0 ∧ 1-r ≤ P.total i w ∧
      ∀ v, P.total i v ≤ P.total i w := by
  obtain ⟨b, hb⟩ := bad
  have hdep (v : Word n) : 0 ≤ P.dep i v :=
    (depth_in_cube hK (P.fixed v).1 v i).1
  have hbt : 1-r ≤ P.total i b :=
    hb.trans (le_add_of_nonneg_right (hdep (flipAt b i)))
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Word n)) (P.total i) ⟨b, Finset.mem_univ b⟩
  have hmax (v : Word n) : P.total i v ≤ P.total i m :=
    hm v (Finset.mem_univ v)
  obtain ⟨u, hu, htop⟩ :
      ∃ u, P.margin i u = 0 ∧ ∀ v, P.total i v ≤ P.total i u := by
    by_cases h : 1-r < P.total i m
    · refine ⟨m, ?_, hmax⟩
      change 1-r < P.dep i m + P.dep i (flipAt m i) at h
      unfold Representatives.margin allowance
      rw [if_pos h]
    · have hle : P.total i m ≤ 1-r := le_of_not_gt h
      refine ⟨b, ?_, fun v => (hmax v).trans (hle.trans hbt)⟩
      have hsum : P.dep i b + P.dep i (flipAt b i) ≤ 1-r :=
        (hmax b).trans hle
      have heq : max (P.dep i b) (P.dep i (flipAt b i)) = 1-r := by
        apply le_antisymm
        · apply max_le
          · exact (le_add_of_nonneg_right (hdep (flipAt b i))).trans hsum
          · exact (le_add_of_nonneg_left (hdep b)).trans hsum
        · exact hb.trans (le_max_left _ _)
      unfold Representatives.margin allowance
      rw [if_neg (not_lt_of_ge hsum), heq, sub_self]
  obtain ⟨v, hv, htotal, hmargin⟩ :
      ∃ v : Word n, v i = true ∧ P.total i v = P.total i u ∧
        P.margin i v = 0 := by
    cases hi : u i with
    | true =>
      exact ⟨u, hi, rfl, hu⟩
    | false =>
      refine ⟨flipAt u i, ?_, ?_, ?_⟩
      · simp [flipAt, hi]
      · unfold Representatives.total
        rw [flip_twice, add_comm]
      · unfold Representatives.margin
        rw [flip_twice, allowance_symm]
        exact hu
  refine ⟨v, ⟨hv, ?_⟩, hmargin, ?_, ?_⟩
  · rw [hmargin]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hr'.le)
  · rw [htotal]
    exact hbt.trans (htop b)
  · intro w
    rw [htotal]
    exact htop w

end NearCube
