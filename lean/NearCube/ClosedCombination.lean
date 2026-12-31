-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ClosedLoss

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {v u c : Word m}
  {i j : Fin m} {a : Coords m} {δ : ℝ}

theorem gap_combination (hz : z ∈ unitCube m) (he : ∑ i, edgeGap v z i = 1) :
    ∑ i, edgeGap v z i • cubeCorner (flipAt v i) = z := by
  ext j
  let p : Euc m →ₗ[ℝ] ℝ := {toFun := fun x => x j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  change p (∑ i, edgeGap v z i • cubeCorner (flipAt v i)) = z j
  rw [map_sum]
  have h (i : Fin m) : p (edgeGap v z i • cubeCorner (flipAt v i)) =
      edgeGap v z i * cubeCorner v j + if i = j then z j - cubeCorner v j else 0 := by
    rw [map_smul,smul_eq_mul]
    change edgeGap v z i * cubeCorner (flipAt v i) j = _
    by_cases hi : i = j
    · subst i
      cases hv : v j <;> simp [edgeGap,cubeCorner,flipAt,hv,abs_of_nonneg (hz j).1,
        abs_of_nonpos (sub_nonpos.mpr (hz j).2)] <;> ring
    simp [cubeCorner,flipAt,Ne.symm hi,hi]
  simp_rw [h]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,he,one_mul]
  simp

theorem closed_gap_strict (hF : F ∈ faceFamily m 1) (hz : z ∈ F.extremePoints ℝ)
    (hne : ∀ u, z ≠ cubeCorner u) (hv : hasPreference F z v) :
    ∑ i, edgeGap v z i < 1 := by
  obtain ⟨a,hb,hl,hp⟩ := hv
  have hZ := hF.2.2.1 hz.1
  have h1 := closed_loss hF hb hp hl
  have h2 (i) (_ : i ∈ Finset.univ) : loss a z * edgeGap v z i ≤ |a i| * edgeGap v z i :=
    mul_le_mul_of_nonneg_right (h1 i).1 (abs_nonneg _)
  have h3 := Finset.sum_le_sum h2
  rw [← Finset.mul_sum,← preferred_loss hZ hp] at h3
  have h4 : ∑ i, edgeGap v z i ≤ 1 := le_of_mul_le_mul_left (by rw [mul_one]; exact h3) hl
  apply h4.lt_of_ne
  intro he
  let I := Finset.univ.filter (fun i => edgeGap v z i ≠ 0)
  have hI (i) (hi : i ∈ I) : cubeCorner (flipAt v i) ∈ F \ {z} := by
    have ht : 0 < edgeGap v z i := lt_of_le_of_ne (abs_nonneg _) (Ne.symm (Finset.mem_filter.mp hi).2)
    refine ⟨(h1 i).2 ?_,fun h => hne (flipAt v i) (Eq.symm h)⟩
    apply (h1 i).1.eq_of_not_lt
    intro hlt
    have h5 := Finset.sum_lt_sum h2 ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_right hlt ht⟩
    rw [← Finset.mul_sum,he,mul_one,← preferred_loss hZ hp] at h5
    exact lt_irrefl _ h5
  have hsum : ∑ i ∈ I, edgeGap v z i = 1 := by
    rw [Finset.sum_subset (Finset.filter_subset _ _)
      (fun i _ hi => show edgeGap v z i = 0 by simpa [I] using hi)]
    exact he
  have hx := (hF.2.1.mem_extremePoints_iff_convex_sdiff.mp hz).2.sum_mem
    (fun i (_ : i ∈ I) => show 0 ≤ edgeGap v z i from abs_nonneg _) hsum hI
  have heq : ∑ i ∈ I, edgeGap v z i • cubeCorner (flipAt v i) = z := by
    rw [Finset.sum_subset (Finset.filter_subset _ _)
      (fun i _ hi => by have : edgeGap v z i = 0 := by simpa [I] using hi
                        rw [this,zero_smul])]
    exact gap_combination hZ he
  rw [heq] at hx
  exact hx.2 rfl

end NearCube
