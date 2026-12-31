-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

theorem mesh_orientation (a : ℝ) : meshSign (decide (0 ≤ a)) * |a| = a := by
  by_cases h : 0 ≤ a
  · simp [meshSign,h,abs_of_nonneg h]
  simp [meshSign,h,abs_of_neg (lt_of_not_ge h)]

theorem mesh_normalize (hm : 0 < m) (hx : x ≠ 0) :
    ∃ (M : ℝ) (p : Word m) (g : Fin m → ℝ), 0 < M ∧
      (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧ (∃ i, g i = 1) ∧
      ∀ t : ℝ, ∀ i, t * x i = -(meshSign (p i) * (g i * (t * M))) := by
  let i : Fin m := ⟨0,hm⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => |x k|)
    ⟨i,Finset.mem_univ _⟩
  have hp : 0 < |x j| := by
    by_contra! h
    exact hx (by
      ext l
      exact abs_nonpos_iff.mp ((hj l (Finset.mem_univ _)).trans h))
  let p : Word m := fun i => decide (0 ≤ -x i)
  refine ⟨|x j|,p,fun i => |x i|/|x j|,hp,fun i =>
    ⟨by positivity,(div_le_one hp).mpr (hj i (Finset.mem_univ _))⟩,
    ⟨j,div_self hp.ne'⟩,fun t l => ?_⟩
  have he : meshSign (p l) * |x l| = -x l := by simpa [p] using mesh_orientation (-x l)
  rw [show |x l| / |x j| * (t * |x j|) = |x l| * t by field_simp,← mul_assoc,he]
  ring

theorem mesh_step_bound (hm : 0 < m) (h : 0 < t) (h' : t < 2) :
    ∃ j : Fin (2*m), (j.val:ℝ)/m ≤ t ∧ t ≤ (j.val:ℝ)/m + 1/m := by
  let j := ⌊t*m⌋₊
  have hp : 0 < (m:ℝ) := by positivity
  have hj : (j:ℝ) ≤ t*m := Nat.floor_le (by positivity)
  have hk : j < 2*m := by exact_mod_cast hj.trans_lt (mul_lt_mul_of_pos_right h' hp)
  refine ⟨⟨j,hk⟩,(div_le_iff₀ hp).mpr hj,?_⟩
  change t ≤ (j:ℝ)/m + 1/m
  rw [← add_div,le_div_iff₀ hp]
  exact (Nat.lt_floor_add_one _).le

end NearCube
