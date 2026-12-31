-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {p : ℝ}

theorem weight_clip (hn : 4000 ≤ n) (hp : p ≤ 1/4000) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∃ v : Fin n → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧ (∀ i, v i ≤ 1/4000) ∧
      ∀ A : Finset (Fin n), (∑ i ∈ A, v i) < p → (∑ i ∈ A, w i) < p := by
  let f (t : ℝ) (i : Fin n) := max (min (w i) (1/4000)) t
  let g (t : ℝ) := ∑ i, f t i
  have hc : Continuous g := by unfold g f; fun_prop
  have h0 : g 0 ≤ 1 := by
    apply le_trans _ hs.le
    exact Finset.sum_le_sum fun i _ => max_le (min_le_left _ _) (hw i)
  have h1 : 1 ≤ g (1/4000) := by
    have h : (4000:ℝ) ≤ n := by exact_mod_cast hn
    have he (i : Fin n) : f (1/4000) i = 1/4000 := max_eq_right (min_le_right _ _)
    unfold g
    simp_rw [he]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/4000 by norm_num)
    hc.continuousOn (show (1:ℝ) ∈ Icc (g 0) (g (1/4000)) from ⟨h0,h1⟩)
  have hf (i) : 0 ≤ f t i := ht.1.trans (le_max_right _ _)
  refine ⟨f t,hf,he,fun i => max_le (min_le_right _ _) ht.2,?_⟩
  intro A hA
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) hA
  intro i hi
  have hsmall := (Finset.single_le_sum (f := f t) (fun j _ => hf j) hi).trans_lt hA
  have hu : min (w i) (1/4000) ≤ f t i := le_max_left _ _
  rcases le_total (w i) (1/4000) with h | h
  · exact (min_eq_left h).symm.trans_le hu
  rw [min_eq_right h] at hu
  linarith

end NearCube
