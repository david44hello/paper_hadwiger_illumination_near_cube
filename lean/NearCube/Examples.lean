-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CubeBasics

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

theorem box_zero_mono {r s : ℝ} (h : r ≤ s) (z : Euc n) : box z r ⊆ box z s :=
  fun _ hx i => le_trans (hx i) h

theorem outer_body (n : ℕ) : IsConvexBody (Q n) :=
  box_body zero_lt_one _

theorem outer_example (hn : 1 ≤ n) :
    IsConvexBody (Q n) ∧ box (0 : Euc n) (2/3) ⊆ Q n ∧ thickHalf n 0.29 ⊆ Q n ∧
    illuminationNumber (Q n) = 2^n := by
  refine ⟨outer_body _, box_zero_mono (by norm_num) _, ?_, (outer_parallelotope n).illuminationNumber hn⟩
  rintro x ⟨y, hy, hs⟩ i
  have hsum : |x i - y i| ≤ ∑ j, |x j - y j| :=
    Finset.single_le_sum (f := fun j => |x j - y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hi : |y i| ≤ 1/2 := by simpa using hy i
  have hl := abs_sub_le (x i) (y i) 0
  change |x i - 0| ≤ 1
  simp only [sub_zero] at hl ⊢
  linarith

/-- The inner cube of the coordinate truncation. -/
theorem box_in_truncation {α : ℝ} (hα : α ≤ 1) :
    box (0 : Euc n) α ⊆ truncated n α := by
  intro x hx
  refine ⟨box_zero_mono hα _ hx, ?_⟩
  calc
    _ ≤ ∑ _i : Fin n, α := Finset.sum_le_sum fun i _ => by simpa using hx i
    _ = α * n := by simp [mul_comm]

theorem unit_meets_faces (n k : ℕ) : unitCube n ∈ faceFamily n k := by
  have h := (witness_unitCube_isConvexBody n).1
  exact ⟨h.isCompact, h.convex, Set.Subset.rfl,
    fun _ _ w => ⟨cubeCorner w, cubeCorner_mem_unitCube _, fun _ _ => rfl⟩⟩

theorem product_example (n m k : ℕ) :
    faceHyp k (unitCube n) (unitCube n ×ˢ unitCube m) := by
  have hb := (witness_unitCube_isConvexBody n).1
  have hf := (witness_unitCube_isConvexBody m).1
  refine ⟨hb, hb.prod hf, Set.Subset.rfl, ?_, ?_⟩
  · ext b
    constructor
    · rintro ⟨⟨x,y⟩, h, rfl⟩
      exact h.1
    · intro h
      obtain ⟨y,hy⟩ := hf.nonempty
      exact ⟨(b,y), ⟨h,hy⟩,rfl⟩
  · intro b hb'
    have eq : sliceAt (unitCube n ×ˢ unitCube m) b = unitCube m := by
      ext x
      exact ⟨fun h => h.2, fun h => ⟨hb'.1,h⟩⟩
    rw [eq]
    exact unit_meets_faces _ _

end NearCube
