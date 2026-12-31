-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FarHalfThick
public import NearCube.FarHalfPoint
public import NearCube.Examples

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

theorem half_band_body (h : halfBand K) (hc : Convex ℝ K) (hk : IsCompact K) :
    IsConvexBody K :=
  ⟨hc,hk,((box_body (by norm_num : (0:ℝ) < 1/2) _).2.2).mono
    (interior_mono h.box_subset)⟩

theorem base_band (n : ℕ) : halfBand (halfBase n) := by
  refine ⟨convexHull_mono (union_subset_union (thick_contains (by norm_num)) Subset.rfl),
    convexHull_min (union_subset (thick_inside (by norm_num)) ?_)
      ((outer_body n).convex.inter (thick_convex n 1))⟩
  intro x hx
  have hs : ∑ i, |x i| ≤ 1 := hx
  exact ⟨one_norm_box n 1 hx,0,fun i => by simp,by simpa using hs⟩

theorem base_body (n : ℕ) : IsConvexBody (halfBase n) := by
  apply half_band_body (base_band n) (convex_convexHull _ _)
  exact compact_two_hulls (thick_convex n 0.316) (one_norm_convex n 1)
    (Set.Nonempty.mono (thick_contains (by norm_num)) (box_body (by norm_num) _).nonempty)
    ⟨0,show (0 : Euc n) ∈ crossBall n by simp [crossBall]⟩ (thick_compact n (by norm_num)) (one_norm_compact (by norm_num) n)

theorem base_inside_raised (i j : Fin n) : halfBase n ⊆ raisedHalf i j :=
  subset_union_left.trans (subset_convexHull ℝ _)

theorem raised_band (i j : Fin n) : halfBand (raisedHalf i j) :=
  ⟨(base_band n).1.trans (base_inside_raised i j),
    convexHull_min (union_subset (base_band n).2 (singleton_subset_iff.mpr (raised_member i j)))
      ((outer_body n).convex.inter (thick_convex n 1))⟩

theorem raised_body (i j : Fin n) : IsConvexBody (raisedHalf i j) := by
  apply half_band_body (raised_band i j) (convex_convexHull _ _)
  have h := base_body n
  exact compact_two_hulls h.convex (convex_singleton _) h.nonempty (singleton_nonempty _)
    h.isCompact isCompact_singleton

end NearCube
