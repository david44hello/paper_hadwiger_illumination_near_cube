-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

def passes (k : ℕ) (V : Finset (Euc m)) : Prop :=
  ∀ H : Finset (Fin m), H.card = k → ∀ w : Word m, ∀ t : Coords m,
    (∀ i, t i ∈ trialGrid) →
    ∃ d ∈ V, trialAgrees (trialWord d) (trialPoint H w t) ∧
      (∀ i, trialPoint H w t i = 0 ∨ trialPoint H w t i = 1 → 0 < |d i|) ∧
      (∀ a : Coords m, trialBound H t a → form (trialCoeff H w a) d < 0)

theorem agrees_on {v w : Word m} {z : Euc m} (h : trialAgrees v z)
    {i : Fin m} (he : z i = cubeCorner w i) : v i = w i := by
  change z i = (if w i then (1:ℝ) else 0) at he
  cases hh : w i
  · exact (h i).1 (by simpa [hh] using he)
  · exact (h i).2 (by simpa [hh] using he)

theorem direction_labels {V : Finset (Euc m)} (hk : k ≤ m)
    (hv : V.card ≤ 2^m) (h : passes k V) :
    ∃ f : Word m → Euc m, (∀ v, trialWord (f v) = v) ∧
      (∀ v i, 0 < |f v i|) ∧ (∀ d ∈ V, f (trialWord d) = d) := by
  obtain ⟨H,_,hH⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset (Fin m)).card by simpa)
  have hl (w : Word m) : ∃ d ∈ V, trialWord d = w ∧ ∀ i, 0 < |d i| := by
    let t := fun i => cubeCorner w i
    have ht (i) : t i ∈ trialGrid := by
      change (if w i then (1:ℝ) else 0) ∈ _
      split <;> simp [trialGrid]
    obtain ⟨d,hd,h1,h2,_⟩ := h H hH w t ht
    have he (i) : trialPoint H w t i = cubeCorner w i := by simp [trialPoint,t]
    refine ⟨d,hd,funext (fun i => agrees_on h1 (he i)),fun i => h2 i ?_⟩
    rw [he]
    change (if w i then (1:ℝ) else 0) = 0 ∨ (if w i then (1:ℝ) else 0) = 1
    split <;> simp
  choose f hf hw hp using hl
  have hi : Function.Injective f := Function.LeftInverse.injective hw
  have hsub : Finset.univ.image f ⊆ V := by
    intro d hd
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hd
    exact hf v
  have he : Finset.univ.image f = V := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ hi]
    simpa [Word,Fintype.card_fun] using hv
  refine ⟨f,hw,hp,fun d hd => ?_⟩
  rw [← he] at hd
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hd
  rw [hw]

end NearCube
