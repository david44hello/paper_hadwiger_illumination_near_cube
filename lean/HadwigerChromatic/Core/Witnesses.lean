-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import HadwigerChromatic.Defs

open Set Finset
open scoped RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic

/-- Non-vacuous witness: `[0, 1]^d` is a convex body and a parallelotope for every `d : ℕ`. -/
theorem witness_unitCube_isConvexBody (d : ℕ) :
    IsConvexBody (unitCube d) ∧ IsParallelotope (unitCube d) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨AffineEquiv.refl ℝ (Euc d), by simp⟩⟩
  · intro x hx y hy a b ha hb hab i
    change a * x i + b * y i ∈ Set.Icc (0 : ℝ) 1
    constructor <;> nlinarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
  · have heq : unitCube d = (WithLp.equiv 2 (Fin d → ℝ)) ⁻¹'
        Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [unitCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi,
        WithLp.equiv_apply, Set.mem_Icc]
    rw [heq]
    exact (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  · refine ⟨WithLp.toLp 2 (fun _ : Fin d => (1 / 2 : ℝ)), ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1 / 4, by norm_num, fun y hy i => ?_⟩
    have hdist : ‖y - WithLp.toLp 2 (fun _ : Fin d => (1 / 2 : ℝ))‖ < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hcoord : |y i - 1 / 2| ≤ ‖y - WithLp.toLp 2 (fun _ : Fin d => (1 / 2 : ℝ))‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (y - WithLp.toLp 2 (fun _ : Fin d => (1 / 2 : ℝ))) i
    have habs : |y i - 1 / 2| < 1 / 4 := lt_of_le_of_lt hcoord hdist
    rw [abs_lt] at habs
    constructor <;> linarith

end HadwigerChromatic
