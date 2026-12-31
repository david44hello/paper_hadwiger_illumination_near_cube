-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

theorem trial_center {D : Word m → Coords m} (ht : trialHits D k)
    (H : Finset (Fin m)) (hH : H.card = k) (w : Word m) :
    ∃ v, (∀ i ∉ H, v i = w i) ∧ (∑ i ∈ H, D v i) < 1/3 := by
  have hgrid : ∀ i : Fin m, (fun _ : Fin m => (1/2 : ℝ)) i ∈ trialGrid := by
    intro i
    simp [trialGrid]
  obtain ⟨v, hv, hc⟩ := ht H hH w (fun _ : Fin m => (1/2 : ℝ)) hgrid
  refine ⟨v, ?_, ?_⟩
  · intro i hi
    have hq : trialPoint H w (fun _ : Fin m => (1/2 : ℝ)) i =
        if w i then (1 : ℝ) else 0 := by
      simp [trialPoint, cubeCorner, hi]
    obtain ⟨h0, h1⟩ := hv i
    cases hw : w i with
    | false => exact h0 (hq.trans (by simp [hw]))
    | true => exact h1 (hq.trans (by simp [hw]))
  · have h := hc (fun _ : Fin m => (2 : ℝ)) (by
      intro i _
      refine ⟨by norm_num, ?_⟩
      split_ifs <;> norm_num)
    have h' : (∑ i ∈ H, (1 + 2 : ℝ) * D v i) < 1 := h
    rw [← Finset.mul_sum] at h'
    linarith

end NearCube
