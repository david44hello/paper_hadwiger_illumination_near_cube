-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Enclosure

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

theorem frame_permutation (G : Euc n ≃ᵃ[ℝ] Euc n)
    (h : ∀ i, axisRow (frameMatrix G i) ∧ G 0 i = 0)
    (hex : ∀ x : Euc n, ∀ i : Fin n, G x i = form (frameMatrix G i) x + G 0 i) :
    G '' Q n = Q n := by
  choose f hf hf' using fun i => (h i).1
  have he (x : Euc n) (i : Fin n) : |G x i| = |x (f i)| := by
    rw [hex, (h i).2, add_zero, form_apply, Finset.sum_eq_single (f i)]
    · rw [abs_mul,hf,one_mul]
    · exact fun j _ hj => by rw [hf' i j hj, zero_mul]
    · simp
  have hs : Function.Surjective f := by
    intro j
    by_contra! hmiss
    let x : Euc n := EuclideanSpace.single j 1
    have hzero : G x = G 0 := by
      ext i
      rw [(h i).2,← abs_eq_zero,he]
      change |(Pi.single j (1:ℝ) : Fin n → ℝ) (f i)| = 0
      simp [Pi.single_apply,hmiss i]
    have hx := congrArg (fun y : Euc n => y j) (G.injective hzero)
    change (Pi.single j (1:ℝ) : Fin n → ℝ) j = 0 at hx
    simp at hx
  ext y
  obtain ⟨x,rfl⟩ := G.surjective y
  rw [G.injective.mem_set_image]
  change (∀ i, |x i - 0| ≤ 1) ↔ (∀ i, |G x i - 0| ≤ 1)
  simp only [sub_zero, he]
  exact ⟨fun hh i => hh _, fun hh j => by obtain ⟨i,rfl⟩ := hs j; exact hh i⟩

end NearCube
