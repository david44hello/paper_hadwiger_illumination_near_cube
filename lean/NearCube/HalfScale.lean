-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.HalfData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

private lemma scale_pair_bounds {A B : Coords n} {s : ℝ} {j : Fin n}
    (hA : ∀ l, 1/2 < A l ∧ A l ≤ 1)
    (hs : 0 < s) (hs1 : s < 1)
    (hj : A j - 1/2 = s * (B j - 1/2))
    (hAB : ∀ l, s * (B l - 1/2) ≤ A l - 1/2)
    (hBA : ∀ l, s * (A l - 1/2) ≤ B l - 1/2) :
    A j - s * B j = (1-s)/2 ∧
      ∀ l, (1-s)/2 ≤ A l - s * B l ∧ A l - s * B l < 3*(1-s)/2 := by
  constructor
  · nlinarith only [hj]
  intro l
  constructor
  · nlinarith only [hAB l]
  · have hsq : 0 ≤ 1 - s^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hs1.le hs.le, hs1.le]
    have hmul := mul_le_mul_of_nonneg_left (hBA l) hs.le
    have hcap := mul_le_mul_of_nonneg_left (hA l).2 hsq
    have hgap := mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hs1)
    nlinarith only [hmul, hcap, hgap]

theorem scale_pair {X Y : Coords n} (hX : ∀ l, 1/2 < X l ∧ X l ≤ 1)
    (hY : ∀ l, 1/2 < Y l ∧ Y l ≤ 1) (hne : X ≠ Y) :
    ∃ (A B : Coords n) (s : ℝ) (j : Fin n),
      ((A = X ∧ B = Y) ∨ (A = Y ∧ B = X)) ∧ 0 < s ∧ s < 1 ∧
      A j - s * B j = (1-s)/2 ∧
      ∀ l, (1-s)/2 ≤ A l - s * B l ∧ A l - s * B l < 3*(1-s)/2 := by
  have hdiff : ¬ ∀ l, X l = Y l := fun h => hne (funext h)
  obtain ⟨k, hk⟩ := not_forall.mp hdiff
  let P : Coords n := fun l => X l - 1/2
  let R : Coords n := fun l => Y l - 1/2
  have hP (l : Fin n) : 0 < P l := sub_pos.mpr (hX l).1
  have hR (l : Fin n) : 0 < R l := sub_pos.mpr (hY l).1
  let f : Fin n → ℝ := fun l => min (P l / R l) (R l / P l)
  have hu : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨k, Finset.mem_univ k⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ f hu
  let s := f j
  have hs : 0 < s :=
    lt_min (div_pos (hP j) (hR j)) (div_pos (hR j) (hP j))
  have hboth (l : Fin n) : s ≤ P l / R l ∧ s ≤ R l / P l := by
    have hm : s ≤ min (P l / R l) (R l / P l) :=
      hj l (Finset.mem_univ l)
    exact le_min_iff.mp hm
  have hPR (l : Fin n) : s * R l ≤ P l :=
    (le_div_iff₀ (hR l)).mp (hboth l).1
  have hRP (l : Fin n) : s * P l ≤ R l :=
    (le_div_iff₀ (hP l)).mp (hboth l).2
  have hs1 : s < 1 := by
    rcases lt_or_gt_of_ne hk with h | h
    · apply lt_of_le_of_lt (hboth k).1
      apply (div_lt_iff₀ (hR k)).mpr
      rw [one_mul]
      change X k - 1/2 < Y k - 1/2
      linarith only [h]
    · apply lt_of_le_of_lt (hboth k).2
      apply (div_lt_iff₀ (hP k)).mpr
      rw [one_mul]
      change Y k - 1/2 < X k - 1/2
      linarith only [h]
  rcases le_total (P j / R j) (R j / P j) with h | h
  · have hsj : s = P j / R j := min_eq_left h
    have he : P j = s * R j := ((eq_div_iff (hR j).ne').mp hsj).symm
    refine ⟨X, Y, s, j, Or.inl ⟨rfl, rfl⟩, hs, hs1, ?_⟩
    exact scale_pair_bounds (A := X) (B := Y) (j := j) hX hs hs1 he hPR hRP
  · have hsj : s = R j / P j := min_eq_right h
    have he : R j = s * P j := ((eq_div_iff (hP j).ne').mp hsj).symm
    refine ⟨Y, X, s, j, Or.inr ⟨rfl, rfl⟩, hs, hs1, ?_⟩
    exact scale_pair_bounds (A := Y) (B := X) (j := j) hY hs hs1 he hRP hPR

end NearCube
