-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.HalfData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

private theorem neighbor_test {x : Coords n} (hx : ∀ l, |x l| ≤ 1)
    {i j : Fin n} (hji : j ≠ i)
    (ho : ∀ l, l ≠ i → l ≠ j → 0.29 ≤ x l)
    (b : Bool) (hf : fails x (neighbor i j b))
    (t u v : ℝ) (ht : 1/2 ≤ t ∧ t ≤ 0.78)
    (huv : 0 ≤ u ∧ 0 ≤ v ∧ u + v < 0.29)
    (hi : |x i - t * neighbor i j b i| ≤ u + 1/2)
    (hj : |x j - t * neighbor i j b j| ≤ v + 1/2) : False := by
  obtain ⟨htlo, hthi⟩ := ht
  obtain ⟨hu, hv, huvlt⟩ := huv
  let f : Fin n → ℝ := fun l =>
    max (|x l - t * neighbor i j b l| - 1/2) 0
  have hsum : overflow x (neighbor i j b) t = f i + f j := by
    change (∑ l, f l) = f i + f j
    calc
      (∑ l, f l) = ∑ l ∈ ({i, j} : Finset (Fin n)), f l := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro l _ hl
        have hli : l ≠ i := by
          intro he
          exact hl (by simp [he])
        have hlj : l ≠ j := by
          intro he
          exact hl (by simp [he])
        have hlo := ho l hli hlj
        have hhi := (abs_le.mp (hx l)).2
        simp only [f, neighbor, if_neg hli, if_neg hlj, mul_one]
        apply max_eq_right
        apply sub_nonpos.mpr
        apply abs_le.mpr
        norm_num at hlo hthi
        constructor <;> linarith
      _ = f i + f j := by
        have hij : i ∉ ({j} : Finset (Fin n)) := by
          simp [hji.symm]
        rw [Finset.sum_insert hij, Finset.sum_singleton]
  have hfi : f i ≤ u :=
    max_le (sub_le_iff_le_add.mpr hi) hu
  have hfj : f j ≤ v :=
    max_le (sub_le_iff_le_add.mpr hj) hv
  have hlow := hf t (by linarith only [htlo])
  rw [hsum] at hlow
  exact (not_lt_of_ge hlow) (lt_of_le_of_lt (add_le_add hfi hfj) huvlt)

theorem negative_excluded {x : Coords n} (hx : ∀ l, |x l| ≤ 1)
    {i j : Fin n} (hji : j ≠ i) (hj : x j < 0)
    (ho : ∀ l, l ≠ i → l ≠ j → 0.29 ≤ x l)
    (hfail : ∀ b, fails x (neighbor i j b)) : False := by
  obtain ⟨hilo, hihi⟩ := abs_le.mp (hx i)
  have hjlo := (abs_le.mp (hx j)).1
  rcases le_or_gt (0.2245 : ℝ) (x i) with h | h
  · norm_num at h
    refine neighbor_test hx hji ho false (hfail false) 0.7245 0 0.289895
      (by norm_num) (by norm_num) ?_ ?_ <;>
      apply abs_le.mpr <;> constructor <;>
      norm_num [neighbor, hji] <;> linarith
  · rcases le_or_gt (-0.775 : ℝ) (x i) with h' | h'
    · norm_num at h h'
      refine neighbor_test hx hji ho true (hfail true) 0.5 0 0.2899
        (by norm_num) (by norm_num) ?_ ?_ <;>
        apply abs_le.mpr <;> constructor <;>
        norm_num [neighbor, hji] <;> linarith
    · norm_num at h h'
      refine neighbor_test hx hji ho true (hfail true) 0.78 0.071 0.172244
        (by norm_num) (by norm_num) ?_ ?_ <;>
        apply abs_le.mpr <;> constructor <;>
        norm_num [neighbor, hji] <;> linarith

end NearCube
