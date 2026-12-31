-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem fill_projection {m k : ℕ} {F : Set (Euc m)} (h : F ∈ faceFamily m k)
    (H : Finset (Fin m)) (hH : H.card = k) (y : Euc m) (hy : y ∈ unitCube m) :
    ∃ x ∈ F, ∀ i ∉ H, x i = y i := by
  let S : Set (Euc m) := {u | ∃ x ∈ F, ∀ i ∉ H, x i = u i}
  have hconv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    obtain ⟨x, hx, hxu⟩ := hu
    obtain ⟨z, hz, hzv⟩ := hv
    refine ⟨a • x + b • z, h.2.1 hx hz ha hb hab, ?_⟩
    intro i hi
    change a * x i + b * z i = a * u i + b * v i
    rw [hxu i hi, hzv i hi]
  have hcorners : (unitCube m).extremePoints ℝ ⊆ S := by
    rw [unitCube_extremePoints_eq]
    rintro _ ⟨w, rfl⟩
    exact h.2.2.2 H hH w
  have hsub : unitCube m ⊆ S := by
    rw [← (unitCube_isPolytope m).convexHull_extremePoints]
    exact convexHull_min hcorners hconv
  exact hsub hy

end NearCube
