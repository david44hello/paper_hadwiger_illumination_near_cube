-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.HalfTranslates
public import NearCube.MainNear

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

theorem axial_sum (z : Euc n) {a : ℝ} (ha : 0 < a) :
    ∑ i, (|z i|/a) • EuclideanSpace.single i (if 0 ≤ z i then a else -a) = z := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have he : (∑ i, z i • EuclideanSpace.single i (1:ℝ)) = z := by
    simpa [e,EuclideanSpace.basisFun_toBasis,PiLp.basisFun_apply] using e.sum_repr z
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro i _
  ext j
  by_cases h : j = i
  · subst j
    by_cases hz : 0 ≤ z i
    · simp [hz,abs_of_nonneg hz,ha.ne']
    simp [hz,abs_of_neg (not_le.mp hz),ha.ne']
  simp [EuclideanSpace.single,h]

theorem axial_hull (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    convexHull ℝ (axialCubes n a) = thickHalf n a := by
  refine Subset.antisymm (convexHull_min (axial_inside _ _) (thick_convex _ _)) ?_
  rintro x ⟨y,hy,hx⟩
  let z := x-y
  let w := fun i => |z i|/a
  let t := fun i => if 0 ≤ z i then a else -a
  let u := fun i => EuclideanSpace.single i (t i)
  have hw : ∑ i, w i ≤ 1 := by
    unfold w
    rw [← Finset.sum_div,div_le_one ha]
    exact hx
  let weights : Option (Fin n) → ℝ := fun k => Option.elim k (1-∑ i, w i) w
  let pts : Option (Fin n) → Euc n := fun k => Option.elim k y (fun i => y+u i)
  have hpos : ∀ i ∈ Finset.univ, 0 ≤ weights i := by
    rintro (_|i) _
    · exact sub_nonneg.mpr hw
    exact div_nonneg (abs_nonneg _) ha.le
  have hone : ∑ i, weights i = 1 := by simp [Fintype.sum_option,weights]
  have hpt : ∀ i ∈ Finset.univ, pts i ∈ convexHull ℝ (axialCubes n a) := by
    rintro (_|i) _
    · exact axial_center hn ha hy
    have ht : |t i| = a := by unfold t; split <;> simp [abs_of_pos ha]
    exact subset_convexHull ℝ _ ⟨i,t i,ht,(axial_eq i (t i) y).mpr hy⟩
  have he := (convex_convexHull ℝ (axialCubes n a)).sum_mem hpos hone hpt
  rw [Fintype.sum_option] at he
  change (1-∑ i, w i) • y + (∑ i, w i • (y+u i)) ∈ _ at he
  simp_rw [smul_add] at he
  rw [Finset.sum_add_distrib,← Finset.sum_smul,
    show ∑ i, w i • u i = z from axial_sum z ha,← add_assoc,← add_smul,sub_add_cancel,
    one_smul,show y + z = x from add_sub_cancel _ _] at he
  exact he

theorem half_translates (hn : 0 < n) (hK : IsConvexBody K)
    (hi : axialCubes n 0.29 ⊆ K) (ho : K ⊆ Q n) : hadwiger K :=
  half hn hK (by rw [← axial_hull hn (by norm_num)]; exact convexHull_min hi hK.convex) ho

end NearCube
