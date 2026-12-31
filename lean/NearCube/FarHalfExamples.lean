-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FarHalfBound
public import NearCube.FarHalfModels

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

theorem base_symmetric (n : ℕ) : IsCentrallySymmetric (halfBase n) := by
  have h : halfBase n ⊆ {x | -x ∈ halfBase n} := by
    apply convexHull_min
    · intro x hx
      apply subset_convexHull ℝ _
      rcases hx with ⟨y,hy,he⟩ | hx
      · left
        refine ⟨-y,fun i => by simpa using hy i,?_⟩
        simp only [PiLp.neg_apply,neg_sub_neg,abs_sub_comm (y _) (x _)]
        exact he
      right
      simpa [crossBall] using hx
    intro x hx y hy a b ha hb he
    change -(a • x + b • y) ∈ halfBase n
    rw [neg_add,← smul_neg,← smul_neg]
    exact (base_body n).convex hx hy ha hb he
  refine ⟨0,fun x => ?_⟩
  rw [smul_zero,zero_sub]
  exact ⟨fun hx => h hx,fun hx => neg_neg x ▸ (show - -x ∈ halfBase n from h hx)⟩

theorem base_thick (n : ℕ) : thickHalf n 0.316 ⊆ halfBase n :=
  subset_union_left.trans (subset_convexHull ℝ _)

/-- Both examples following Proposition 5.1, including nonsymmetry and
the larger 0.316 cross in both examples. -/
theorem half_distance_examples (hij : i ≠ j) :
    IsConvexBody (halfBase n) ∧ IsCentrallySymmetric (halfBase n) ∧
    halfBand (halfBase n) ∧ thickHalf n 0.316 ⊆ halfBase n ∧
    IsConvexBody (raisedHalf i j) ∧ ¬ IsCentrallySymmetric (raisedHalf i j) ∧
    halfBand (raisedHalf i j) ∧ thickHalf n 0.316 ⊆ raisedHalf i j :=
  ⟨base_body n,base_symmetric n,base_band n,base_thick n,
    raised_body i j,raised_asymmetric hij,raised_band i j,
    (base_thick n).trans (base_inside_raised i j)⟩

theorem half_examples_limit {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ sym : Prop, ∃ K : Set (Euc n),
      IsConvexBody K ∧ (IsCentrallySymmetric K ↔ sym) ∧
      K ⊆ Q n ∧ thickHalf n 0.316 ⊆ K ∧ |cubeDistance K - 2| < ε := by
  filter_upwards [half_distance_uniform he,eventually_ge_atTop 2] with n hl hn
  intro sym
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := fun he => by have : (0:ℕ) = 1 := congrArg Fin.val he;omega
  obtain ⟨h₀,hs,hb,ht,h₁,ha,hc,hu⟩ := half_distance_examples hij
  by_cases h : sym
  · exact ⟨_,h₀,iff_of_true hs h,hb.2.trans inter_subset_left,ht,hl _ h₀ hb⟩
  exact ⟨_,h₁,iff_of_false ha h,hc.2.trans inter_subset_left,hu,hl _ h₁ hc⟩

end NearCube
