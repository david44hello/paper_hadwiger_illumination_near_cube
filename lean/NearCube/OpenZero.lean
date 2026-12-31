-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {a b : Coords m} {v w : Word m}
  {i : Fin m} {A : Finset (Word m)}

theorem zero_loss_inward (hz : z ∈ unitCube m) (ha : a ≠ 0) (hl : loss a z = 0)
    {d : Euc m} (hw : pointsIn v d) (he : trialAgrees v z) :
    form a d < 0 := by
  obtain ⟨u, hu, rfl⟩ := hw
  have hcoord : ∀ j : Fin m, inwardAt v u j = trialSign v j * u j := fun j => by
    simp [inwardAt]
  have hnonneg : ∀ j : Fin m, 0 ≤ max (a j) 0 - a j * z j := fun j => by
    have hzj : 0 ≤ z j ∧ z j ≤ 1 := hz j
    rcases le_total 0 (a j) with h | h
    · nlinarith [le_max_left (a j) 0, hzj.2]
    · nlinarith [le_max_right (a j) 0, hzj.1]
  have hzero : ∀ j : Fin m, max (a j) 0 - a j * z j = 0 := fun j => by
    have hsplit : (max (a j) 0 - a j * z j) +
        ∑ k ∈ Finset.univ.erase j, (max (a k) 0 - a k * z k) = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun k => max (a k) 0 - a k * z k) (Finset.mem_univ j)]
      exact hl
    have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase j, (max (a k) 0 - a k * z k) :=
      Finset.sum_nonneg fun k _ => hnonneg k
    have hj := hnonneg j
    linarith
  have hterm_lt : ∀ j : Fin m, a j ≠ 0 → a j * inwardAt v u j < 0 := fun j haj => by
    rw [hcoord j]
    have hj0 := hzero j
    rcases lt_trichotomy (a j) 0 with hneg | heq | hpos
    · have hzj : z j = 0 := by
        have h1 : a j * z j = a j * 0 := by
          rw [max_eq_right (le_of_lt hneg)] at hj0
          linarith
        exact mul_left_cancel₀ (ne_of_lt hneg) h1
      have hvj : v j = false := (he j).1 hzj
      have hts : trialSign v j = 1 := by simp [trialSign, hvj]
      rw [hts]
      nlinarith [hu j]
    · exact absurd heq haj
    · have hzj : z j = 1 := by
        have h1 : a j * z j = a j * 1 := by
          rw [max_eq_left (le_of_lt hpos)] at hj0
          linarith
        exact mul_left_cancel₀ (ne_of_gt hpos) h1
      have hvj : v j = true := (he j).2 hzj
      have hts : trialSign v j = -1 := by simp [trialSign, hvj]
      rw [hts]
      nlinarith [hu j]
  have hterm_le : ∀ j : Fin m, a j * inwardAt v u j ≤ 0 := fun j => by
    by_cases haj : a j = 0
    · simp [haj]
    · exact le_of_lt (hterm_lt j haj)
  have hne : ∃ j : Fin m, a j ≠ 0 := by
    by_contra h
    apply ha
    ext j
    simp only [Pi.zero_apply]
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨j₀, hj₀⟩ := hne
  rw [form_apply, ← Finset.add_sum_erase Finset.univ (fun j => a j * inwardAt v u j)
    (Finset.mem_univ j₀)]
  have hrest : ∑ j ∈ Finset.univ.erase j₀, a j * inwardAt v u j ≤ 0 :=
    Finset.sum_nonpos fun j _ => hterm_le j
  have hlt := hterm_lt j₀ hj₀
  linarith

end NearCube
