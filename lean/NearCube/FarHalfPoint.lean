-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FarHalfFrame

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

def halfBase (n : ℕ) : Set (Euc n) := convexHull ℝ (thickHalf n 0.316 ∪ crossBall n)

def raisedPoint (i j : Fin n) : Euc n :=
  WithLp.toLp 2 (fun l => if l = i then 1 else if l = j then 1/4 else 0)

def raisedHalf (i j : Fin n) := convexHull ℝ (halfBase n ∪ {raisedPoint i j})

theorem half_axis_pos (i : Fin n) : EuclideanSpace.single i (1:ℝ) ∈ crossBall n := by
  simp [crossBall,EuclideanSpace.single,abs_ite]

theorem half_axis_neg (i : Fin n) : -EuclideanSpace.single i (1:ℝ) ∈ crossBall n := by
  simp [crossBall,EuclideanSpace.single,abs_ite]

theorem raised_member (i j : Fin n) : raisedPoint i j ∈ Q n ∩ thickHalf n 1 := by
  let a := WithLp.toLp 2 (fun l : Fin n => if l = i then (1:ℝ)/2 else if l = j then 1/4 else 0)
  refine ⟨?_,a,?_,?_⟩
  · intro l
    simp only [raisedPoint,WithLp.ofLp_toLp,PiLp.zero_apply,sub_zero]
    split_ifs <;> norm_num
  · intro l
    simp only [a,WithLp.ofLp_toLp,PiLp.zero_apply,sub_zero]
    split_ifs <;> norm_num
  rw [Finset.sum_eq_single i]
  · norm_num [a,raisedPoint]
  · intro l _ hl
    simp [a,raisedPoint,hl]
  simp

theorem half_center_zero (h : halfBand K) (c : Euc n)
    (hc : ∀ x, x ∈ K ↔ (2 : ℝ) • c - x ∈ K) : c = 0 := by
  ext i
  have ha := (h.2 ((hc _).mp (h.cross_subset (half_axis_pos i)))).1 i
  have hb := (h.2 ((hc _).mp (h.cross_subset (half_axis_neg i)))).1 i
  simp only [PiLp.sub_apply,PiLp.zero_apply,PiLp.neg_apply,PiLp.smul_apply,smul_eq_mul,
    sub_zero,show EuclideanSpace.single i (1:ℝ) i = 1 by simp,abs_le] at ha hb ⊢
  linarith

end NearCube
