-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

private lemma trialGrid_mem_Icc {x : ℝ} (hx : x ∈ trialGrid) : x ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [trialGrid, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

private lemma trialPoint_mem_unitCube (H : Finset (Fin m)) (w : Word m) (t : Coords m)
    (ht : ∀ i, t i ∈ trialGrid) : trialPoint H w t ∈ unitCube m := by
  intro i
  change (if i ∈ H then t i else cubeCorner w i) ∈ Set.Icc (0 : ℝ) 1
  by_cases hi : i ∈ H
  · rw [if_pos hi]
    exact trialGrid_mem_Icc (ht i)
  · rw [if_neg hi]
    exact cubeCorner_mem_unitCube w i

private lemma trialContact_mem_unitCube (H : Finset (Fin m)) (w : Word m) (t : Coords m)
    (ht : ∀ i, t i ∈ trialGrid) (G : Finset (Fin m)) (v : Word m) :
    trialContact H w t G v ∈ unitCube m := by
  intro i
  change (if i ∉ G then cubeCorner v i else
    if i ∈ H then t i else 1 - cubeCorner w i) ∈ Set.Icc (0 : ℝ) 1
  by_cases hG : i ∉ G
  · rw [if_pos hG]
    exact cubeCorner_mem_unitCube v i
  · rw [if_neg hG]
    by_cases hH : i ∈ H
    · rw [if_pos hH]
      exact trialGrid_mem_Icc (ht i)
    · rw [if_neg hH]
      have hw : 0 ≤ cubeCorner w i ∧ cubeCorner w i ≤ 1 := cubeCorner_mem_unitCube w i
      exact ⟨by linarith [hw.2], by linarith [hw.1]⟩

theorem trial_profile (H : Finset (Fin m)) (w : Word m) (t : Coords m)
    (ht : ∀ i, t i ∈ trialGrid) (k : ℕ) :
    ∃ p : Profile m k, start p = trialPoint H w t ∧
      ∀ (G : {G : Finset (Fin m) // G.card = k}) (v : Word m),
        (p (some (G,v))).val = trialContact H w t G.val v := by
  let p : Profile m k := fun j =>
    match j with
    | none => ⟨trialPoint H w t, trialPoint_mem_unitCube H w t ht⟩
    | some (G, v) =>
      ⟨trialContact H w t G.val v,
        ⟨trialContact_mem_unitCube H w t ht G.val v,
          fun i hi => by
            change (if i ∉ G.val then cubeCorner v i else
              if i ∈ H then t i else 1 - cubeCorner w i) = cubeCorner v i
            exact if_pos hi⟩⟩
  exact ⟨p, rfl, fun _ _ => rfl⟩

end NearCube
