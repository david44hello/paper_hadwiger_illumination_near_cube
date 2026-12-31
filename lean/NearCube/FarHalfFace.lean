-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FarHalfPoint

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

def westSide (i : Fin n) : Set (Euc n) :=
  {x | -1 < x i ∨ x = -EuclideanSpace.single i (1:ℝ)}

theorem west_convex (i : Fin n) : Convex ℝ (westSide i) := by
  intro x hx y hy p q hp hq he
  rcases hp.eq_or_lt with h|hp
  · have h' : q = 1 := by linarith
    simpa [← h,h'] using hy
  rcases hq.eq_or_lt with h|hq
  · have h' : p = 1 := by linarith
    simpa [← h,h'] using hx
  change (-1 < x i ∨ x = _) at hx
  change (-1 < y i ∨ y = _) at hy
  change -1 < p * x i + q * y i ∨ _
  have hv : (-EuclideanSpace.single i (1:ℝ)) i = -1 := by simp
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · left
    nlinarith [mul_lt_mul_of_pos_left hx hp,mul_lt_mul_of_pos_left hy hq]
  · left;rw [hv];nlinarith
  · left;rw [hv];nlinarith
  right
  rw [← add_smul,he,one_smul]

theorem west_ball (i : Fin n) : crossBall n ⊆ westSide i := by
  intro x hx
  change ∑ j, |x j| ≤ 1 at hx
  by_cases h : -1 < x i
  · exact Or.inl h
  have hu : |x i| ≤ 1 := (Finset.single_le_sum (f := fun j => |x j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hx
  have he : x i = -1 := le_antisymm (not_lt.mp h) (abs_le.mp hu).1
  right
  ext j
  by_cases hj : j = i
  · subst j;simpa using he
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),he,abs_neg,abs_one] at hx
  have hz := Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩ : j ∈ Finset.univ.erase i)
  have hj0 : x j = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x j)])
  simp [hj0,EuclideanSpace.single,Pi.single_apply,hj]

theorem west_thick (i : Fin n) : thickHalf n 0.316 ⊆ westSide i := by
  rintro x ⟨y,hy,he⟩
  have h1 : |x i - y i| ≤ 0.316 := (Finset.single_le_sum (f := fun j => |x j - y j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans he
  have h2 : |y i - 0| ≤ 1/2 := hy i
  exact Or.inl (by linarith [(abs_le.mp h1).1,(abs_le.mp h2).1])

theorem raised_west (i j : Fin n) : raisedHalf i j ⊆ westSide i := by
  apply convexHull_min _ (west_convex i)
  apply union_subset (convexHull_min (union_subset (west_thick i) (west_ball i)) (west_convex i))
  exact singleton_subset_iff.mpr (Or.inl (by norm_num [raisedPoint]))

end NearCube
