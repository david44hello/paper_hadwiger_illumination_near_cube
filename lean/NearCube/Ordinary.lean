-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

/-- A point on the boundary cannot have entered the interior by a zero step. -/
theorem illuminates_of_unit_step {x v : Euc n} (hx : x ∈ frontier K)
    (h : x + v ∈ interior K) : Illuminates K v x := by
  refine ⟨?_, 1, one_pos, by simpa using h⟩
  intro hv
  exact hx.2 (by simpa [hv] using h)

/-- Rounding to the center of a half-cube leaves a remainder in the closed half-cube. -/
theorem half_step {x : Euc n} (hx : x ∈ Q n) :
    ∃ w : Word n, x - (1/2 : ℝ) • signedVertex w ∈ box (0 : Euc n) (1/2) := by
  let w : Word n := fun i => decide (0 ≤ x i)
  refine ⟨w, ?_⟩
  intro i
  have hi : |x i| ≤ 1 := by simpa using hx i
  obtain ⟨hl, hu⟩ := abs_le.mp hi
  change |x i - (1/2 : ℝ) * (if w i then 1 else -1) - 0| ≤ 1/2
  by_cases h : 0 ≤ x i
  · simp only [w, decide_eq_true h, ite_true, abs_le]; constructor <;> linarith
  · simp only [w, decide_eq_false h, Bool.false_eq_true, ite_false, abs_le]; constructor <;> linarith

/-- One translate of each of the 2^n half-cubes sends its points to the interior. -/
theorem by_half_steps (hK : IsConvexBody K) (hout : K ⊆ Q n)
    (z : Euc n) (hin : ∀ y ∈ box (0 : Euc n) (1/2), y + z ∈ interior K) :
    illuminationNumber K ≤ 2^n := by
  let v : Word n → Euc n := fun w => z - (1/2 : ℝ) • signedVertex w
  let V := Finset.univ.image v
  have hcard : V.card ≤ 2^n := by
    refine (Finset.card_image_le).trans ?_
    simp [Word]
  apply le_trans _ hcard
  apply minLights_le_of_illuminatesSet
  intro x hx
  obtain ⟨w, hw⟩ := half_step (hout (hK.frontier_subset hx))
  refine ⟨v w, Finset.mem_image_of_mem v (Finset.mem_univ w), illuminates_of_unit_step hx ?_⟩
  rw [show x + v w = x - (1/2 : ℝ) • signedVertex w + z by unfold v; abel]
  exact hin _ hw

theorem strict_box_mem_interior {z y : Euc n} {r : ℝ}
    (hy : ∀ i, |y i - z i| < r) : y ∈ interior (box z r) := by
  let U : Fin n → Set (Euc n) := fun i => {u | |u i - z i| < r}
  have ho : ∀ i, IsOpen (U i) := fun i =>
    isOpen_lt (by fun_prop : Continuous fun u : Euc n => |u i - z i|) continuous_const
  refine mem_interior.mpr ⟨⋂ i, U i, ?_, isOpen_iInter_of_finite ho, mem_iInter.mpr hy⟩
  intro u hu i
  exact le_of_lt (show |u i - z i| < r from mem_iInter.mp hu i)

/-- The upper bound works for any translate of a cube of scale strictly above one half. -/
theorem translated_bound (hK : IsConvexBody K) {r : ℝ} (hr : 1/2 < r)
    {z : Euc n} (hin : box z r ⊆ K) (hout : K ⊆ Q n) :
    illuminationNumber K ≤ 2^n := by
  apply by_half_steps hK hout z
  intro y hy
  apply interior_mono hin
  apply strict_box_mem_interior
  intro i
  have hi : |y i| ≤ 1/2 := by simpa using hy i
  change |y i + z i - z i| < r
  simpa using lt_of_le_of_lt hi hr

/-- Positive one-norm thickening puts the entire closed half-cube in the interior. -/
theorem half_bound (hK : IsConvexBody K) {a : ℝ} (ha : 0 < a)
    (hin : thickHalf n a ⊆ K) (hout : K ⊆ Q n) :
    illuminationNumber K ≤ 2^n := by
  apply by_half_steps hK hout 0
  intro y hy
  rw [add_zero]
  have hcont : Continuous (fun u : Euc n => ∑ i, |u i - y i|) := by fun_prop
  refine mem_interior.mpr ⟨{u : Euc n | ∑ i, |u i - y i| < a}, ?_,
    isOpen_lt hcont continuous_const, ?_⟩
  · intro u hu
    exact hin ⟨y, hy, le_of_lt hu⟩
  · simpa using ha

end NearCube
