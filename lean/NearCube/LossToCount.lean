-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FrameData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

private def lossWord (u : Coords n) (A : Finset (Fin n)) : Word n :=
  fun i => if 0 ≤ u i then decide (i ∉ A) else decide (i ∈ A)

private lemma lossWord_injective (u : Coords n) :
    Function.Injective (lossWord u) := by
  intro A B h
  apply Finset.ext
  intro i
  have hi := congrFun h i
  by_cases hp : 0 ≤ u i <;>
    by_cases ha : i ∈ A <;>
    by_cases hb : i ∈ B <;>
    simp [lossWord, hp, ha, hb] at hi ⊢

private lemma lossWord_coord (u : Coords n) (A : Finset (Fin n)) (i : Fin n) :
    u i * cubeCorner (lossWord u A) i =
      max (u i) 0 - (if i ∈ A then |u i| else 0) := by
  change u i * (if lossWord u A i then (1 : ℝ) else 0) = _
  by_cases hp : 0 ≤ u i
  · by_cases ha : i ∈ A <;>
      simp [lossWord, hp, ha, max_eq_left hp, abs_of_nonneg hp]
  · have hn : u i ≤ 0 := (lt_of_not_ge hp).le
    by_cases ha : i ∈ A <;>
      simp [lossWord, hp, ha, max_eq_right hn, abs_of_nonpos hn]

private lemma lossWord_form (u : Coords n) (A : Finset (Fin n)) :
    form u (cubeCorner (lossWord u A)) =
      (∑ i, max (u i) 0) - ∑ i ∈ A, |u i| := by
  rw [form_apply]
  calc
    _ = ∑ i, (max (u i) 0 - (if i ∈ A then |u i| else 0)) := by
      exact Finset.sum_congr rfl fun i _ => lossWord_coord u A i
    _ = _ := by
      have hf : (Finset.univ.filter fun i => i ∈ A) = A := by
        ext i
        simp
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hf]

private lemma lossWord_absent {x : Euc n} {u : Coords n}
    (hu : ∀ y ∈ K, form u y ≤ form u x)
    (A : Finset (Fin n)) (hA : ∑ i ∈ A, |u i| < loss u x) :
    lossWord u A ∈ absent K := by
  unfold absent
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hk
  have hs := hu _ hk
  rw [lossWord_form, form_apply] at hs
  rw [loss, Finset.sum_sub_distrib] at hA
  linarith

theorem absence_count {x : Euc n} {u : Coords n} (hu : ∀ y ∈ K, form u y ≤ form u x)
    (O : Finset (Fin n)) (r : ℕ) :
    ((O.powersetCard r).filter (fun A => ∑ i ∈ A, |u i| < loss u x)).card ≤
      (absent K).card := by
  refine Finset.card_le_card_of_injOn (lossWord u) ?_ (lossWord_injective u).injOn
  intro A hA
  exact lossWord_absent hu A (Finset.mem_filter.mp hA).2

end NearCube
