-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FarHalfCompact

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

open scoped Pointwise

theorem thick_sum (n : ℕ) (a : ℝ) :
    thickHalf n a = box 0 (1/2) + oneNormBall n a := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨y,hy,x-y,he,add_sub_cancel _ _⟩
  rintro ⟨y,hy,z,hz,rfl⟩
  refine ⟨y,hy,?_⟩
  simpa using (show ∑ i, |z i| ≤ a from hz)

theorem thick_convex (n : ℕ) (a : ℝ) : Convex ℝ (thickHalf n a) := by
  rw [thick_sum]
  exact (box_body (by norm_num : (0:ℝ) < 1/2) _).convex.add (one_norm_convex n a)

theorem thick_compact (n : ℕ) {a : ℝ} (ha : 0 < a) : IsCompact (thickHalf n a) := by
  rw [thick_sum]
  exact (box_body (by norm_num : (0:ℝ) < 1/2) _).isCompact.add (one_norm_compact ha n)

theorem thick_contains {a : ℝ} (ha : 0 ≤ a) :
    box (0 : Euc n) (1/2) ⊆ thickHalf n a :=
  fun x hx => ⟨x,hx,by simpa using ha⟩

theorem thick_inside {a : ℝ} (ha : a ≤ 1/2) :
    thickHalf n a ⊆ Q n ∩ thickHalf n 1 := by
  rintro x ⟨y,hy,he⟩
  refine ⟨fun i => ?_,y,hy,he.trans (by linarith)⟩
  have hh : |x i - y i| ≤ a := (Finset.single_le_sum (f := fun j => |x j - y j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans he
  exact (abs_sub_le (x i) (y i) ((0:Euc n) i)).trans (by linarith [hy i])

end NearCube
