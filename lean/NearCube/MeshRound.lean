-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshError

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

theorem round_below (hN : 0 < N) (ha : 0 ≤ a) (p : Bool) :
    ∃ y : Mesh N, y.1 = p ∧ meshLevel y ≤ a ∧ min 1 a ≤ meshLevel y + 1/N := by
  let x := min 1 a
  have hx : 0 ≤ x := le_min zero_le_one ha
  have hu : x ≤ 1 := min_le_left _ _
  have hp : 0 < (N:ℝ) := by positivity
  let k := ⌊x*N⌋₊
  have hk : (k:ℝ) ≤ x*N := Nat.floor_le (by positivity)
  have hk' : k ≤ N := by
    exact_mod_cast hk.trans (mul_le_of_le_one_left hp.le hu)
  refine ⟨(p,⟨k,by omega⟩),rfl,(div_le_iff₀ hp).mpr
    (hk.trans (mul_le_mul_of_nonneg_right (min_le_right 1 a) hp.le)),?_⟩
  change x ≤ (k:ℝ)/N + 1/N
  rw [← add_div,le_div_iff₀ hp]
  exact (Nat.lt_floor_add_one _).le

theorem round_above (hN : 0 < N) (ha : 0 ≤ a) (hu : a ≤ 1) (p : Bool) :
    ∃ y : Mesh N, y.1 = p ∧ a ≤ meshLevel y ∧ meshLevel y ≤ a + 1/N := by
  have hp : 0 < (N:ℝ) := by positivity
  let k := ⌈a*N⌉₊
  have hk : k ≤ N := Nat.ceil_le.mpr (mul_le_of_le_one_left hp.le hu)
  refine ⟨(p,⟨k,by omega⟩),rfl,(le_div_iff₀ hp).mpr (Nat.le_ceil _),?_⟩
  change (k:ℝ)/N ≤ _
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ a*N)).le

theorem mesh_of_lt (hN : 0 < N) (h : meshLevel y + cellLevel v < 1) : meshAllows y v := by
  have ht := (mesh_level_mem hN y).1
  have hv : v.2.val ≠ N := by
    intro he
    rw [cellLevel,ite_eq_left he] at h
    linarith
  rw [meshLevel,cellLevel,ite_eq_right hv,← add_div,div_lt_iff₀ (by positivity),one_mul] at h
  have h' : y.2.val + (v.2.val+1) < N := by exact_mod_cast h
  exact Or.inr (by omega)

theorem signed_cell (p : Bool) (b : ℝ) (v : Mesh N) :
    |cellValue v - meshSign p * b| = if p = v.1 then |b-cellLevel v| else |b+cellLevel v| := by
  by_cases he : p = v.1
  · rw [ite_eq_left he,he,cellValue,← mul_sub,abs_mul,mesh_sign_abs,one_mul,abs_sub_comm]
  have h : meshSign p = -meshSign v.1 := by
    cases h1 : p <;> cases h2 : v.1 <;> simp [meshSign,h1,h2] at he ⊢
  rw [ite_eq_right he,cellValue,h,neg_mul,sub_neg_eq_add,← mul_add,abs_mul,
    mesh_sign_abs,one_mul,add_comm]

theorem lower_cell (hN : 0 < N) (ha : 0 ≤ a) (hab : a ≤ b) (hba : b ≤ a + ε)
    (hy : meshLevel y ≤ a) (hl : min 1 a ≤ meshLevel y + ε)
    (he : |cellValue v - meshSign y.1 * b| < 1) :
    meshAllows y v ∧ cellError y v ≤ |cellValue v - meshSign y.1 * b| + 2*ε := by
  have hp : 0 ≤ ε := by linarith
  obtain ⟨h1,h2⟩ := cell_level_mem hN v
  rw [signed_cell] at he ⊢
  by_cases h : y.1 = v.1
  · rw [ite_eq_left h,cell_same h,abs_le]
    have hu := le_abs_self (b-cellLevel v)
    have hd := neg_le_abs (b-cellLevel v)
    have hq := abs_nonneg (b-cellLevel v)
    refine ⟨Or.inl h,?_,by linarith⟩
    rcases le_total 1 a with h|h
    · rw [min_eq_left h] at hl
      linarith
    rw [min_eq_right h] at hl
    linarith
  rw [ite_eq_right h,abs_of_nonneg (by linarith : 0 ≤ b+cellLevel v)] at he ⊢
  rw [cell_opp h]
  exact ⟨mesh_of_lt hN (by linarith),by linarith⟩

end NearCube
