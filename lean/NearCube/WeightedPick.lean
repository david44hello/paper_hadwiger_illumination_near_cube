-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {α : Type} [Fintype α] {P f : α → ℝ} {b : ℝ}

theorem weighted_pick (hp : ∀ i, 0 ≤ P i) (ht : ∑ i, P i = 1)
    (hb : ∑ i, P i * f i ≤ b) : ∃ i, f i ≤ b := by
  have h : ∃ i, 0 < P i := by
    by_contra! hn
    have hh := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hn i)
    linarith
  obtain ⟨i,hi⟩ := h
  by_contra! hf
  have hlt : (∑ j, P j * b) < ∑ j, P j * f j :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hf j).le (hp j))
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (hf i) hi⟩
  rw [← Finset.sum_mul,ht,one_mul] at hlt
  exact hlt.not_ge hb

end NearCube
