-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

theorem trial_support {H G : Finset (Fin m)} (h : H.card = G.card) (v w : Word m)
    {t a : Coords m} (ha : trialBound H t a) :
    form (trialCoeff H w a) (trialContact H w t G v) ≤
    form (trialCoeff H w a) (trialPoint H w t) := by
  have hx (i : Fin m) :
      trialCoeff H w a i * trialContact H w t G v i -
      trialCoeff H w a i * trialPoint H w t i ≤
      (if i ∈ H then (1:ℝ) else 0) - (if i ∈ G then (1:ℝ) else 0) := by
    rw [← mul_sub]
    change (if i ∈ H then a i else -trialSign w i) *
      ((if i ∉ G then cubeCorner v i else if i ∈ H then t i else 1-cubeCorner w i) -
      (if i ∈ H then t i else cubeCorner w i)) ≤ _
    by_cases hi : i ∈ H
    · by_cases hg : i ∈ G
      · simp [hi,hg]
      · simpa [hi,hg] using ha i hi _ (cubeCorner_mem_unitCube v i)
    · have hb := cubeCorner_mem_unitCube v i
      have he : cubeCorner w i = (if w i then (1:ℝ) else 0) := rfl
      by_cases hg : i ∈ G <;> cases hw : w i <;>
        simp [hi,hg,trialSign,he,hw] <;> linarith [hb.1,hb.2]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hx i
  have hf (J : Finset (Fin m)) : (∑ i, if i ∈ J then (1:ℝ) else 0) = J.card := by
    rw [← Finset.sum_filter,show Finset.univ.filter (fun i => i ∈ J) = J by ext; simp]
    simp
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hf H,hf G,h,sub_self] at hsum
  exact sub_nonpos.mp hsum

end NearCube
