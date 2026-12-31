-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

theorem trial_tight {D : Word m → Coords m} (hm : 2*k < m)
    (ht : trialHits D k) : tightWeights D k := by
  intro v H hH
  obtain ⟨s, hs⟩ : ∃ s : Coords m, ∀ i, s i = if v i then (1:ℝ) else 0 :=
    ⟨fun i => if v i then (1:ℝ) else 0, fun _ => rfl⟩
  have hgrid : ∀ i, s i ∈ trialGrid := by
    intro i
    rw [hs i]
    cases v i <;> simp [trialGrid]
  have hz : ∀ i, trialPoint H v s i = if v i then (1:ℝ) else 0 := by
    intro i
    by_cases h : i ∈ H <;> simp [trialPoint, cubeCorner, h, hs i]
  obtain ⟨u, hu, hc⟩ := ht H hH v s hgrid
  have huv : ∀ i, u i = v i := by
    intro i
    obtain ⟨h0, h1⟩ := hu i
    rw [hz i] at h0 h1
    cases hv : v i
    · exact h0 (by simp [hv])
    · exact h1 (by simp [hv])
  have hone : ∀ i ∈ H, 0 ≤ (fun _ : Fin m => (1:ℝ)) i ∧
      (fun _ : Fin m => (1:ℝ)) i * (if u i then s i else 1 - s i) ≤ 1 := by
    intro i _
    cases hv : v i <;> simp [huv i, hs i, hv]
  have h := hc (fun _ => (1:ℝ)) hone
  have huv' : u = v := funext huv
  rw [huv'] at h
  have h2 : (∑ i ∈ H, (1 + (1:ℝ)) * D v i) < 1 := h
  rw [← Finset.mul_sum] at h2
  linarith

end NearCube
