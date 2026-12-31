-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

theorem trial_weight {H : Finset (Fin m)} {d : Euc m} (v w : Word m)
    {c : Coords m} (h : ∀ i, trialSign v i * d i = |d i|)
    (he : ∀ i ∉ H, v i = w i)
    (hb : form (trialCoeff H w (fun i => trialSign v i * c i)) d < 0) :
    (∑ i ∈ H, (1+c i)*|d i|) < ∑ i, |d i| := by
  have hh (i : Fin m) :
      trialCoeff H w (fun j => trialSign v j*c j) i * d i =
      (if i ∈ H then (1+c i)*|d i| else 0) - |d i| := by
    unfold trialCoeff
    by_cases hi : i ∈ H
    · rw [if_pos hi,if_pos hi,← h i]
      ring
    · rw [if_neg hi,if_neg hi,← h i]
      simp [trialSign,he i hi]
  rw [form_apply] at hb
  simp_rw [hh] at hb
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,show Finset.univ.filter
    (fun i => i ∈ H) = H by ext; simp] at hb
  exact sub_neg.mp hb

end NearCube
