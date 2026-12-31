-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ColorLog

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

/-- Approximate any open interval of ratios below 2 by a power of three
divided by a power of two, with both exponents positive. -/
theorem color_ratio_hit {l u : ℝ} (hl : 0 < l) (hu : l < u) (hu2 : u ≤ 2) :
    ∃ s b : ℕ, 0 < s ∧ 0 < b ∧ (3:ℝ)^b / 2^s ∈ Ioo l u := by
  let C := AddCircle (Real.log 2)
  let d : C := ↑(Real.log 3)
  let f : ℝ → C := fun x => ↑x
  have ho : IsOpenMap f := QuotientAddGroup.isOpenMap_coe
  let S := Real.exp ⁻¹' Ioo l u
  have hS : IsOpen S := isOpen_Ioo.preimage Real.continuous_exp
  obtain ⟨z,hz,hz'⟩ := exists_between hu
  have hZ : Real.log z ∈ S := by
    change Real.exp (Real.log z) ∈ Ioo l u
    rw [Real.exp_log (hl.trans hz)]
    exact ⟨hz,hz'⟩
  have hO : IsOpen ((fun w : C => w + d) ⁻¹' (f '' S)) :=
    (ho _ hS).preimage (continuous_id.add continuous_const)
  have hN : ((fun w : C => w + d) ⁻¹' (f '' S)).Nonempty :=
    ⟨f (Real.log z) - d,Real.log z,hZ,(sub_add_cancel _ _).symm⟩
  obtain ⟨n,y,hy,he⟩ := three_log_dense.exists_mem_open hO hN
  change Real.exp y ∈ Ioo l u at hy
  have ht : y < Real.log 3 := Real.exp_lt_exp.mp (by
    rw [Real.exp_log (by norm_num : (0:ℝ) < 3)]
    linarith [hy.2])
  have h0 : (↑((n+1:ℕ) • Real.log 3 - y) : AddCircle (Real.log 2)) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_nsmul,add_smul,one_smul,sub_eq_zero]
    exact he.symm
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h0
  rw [zsmul_eq_mul,nsmul_eq_mul] at hk
  have hp : 0 < (k:ℝ) * Real.log 2 := by
    rw [hk,Nat.cast_add,Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.log_pos (by norm_num : (1:ℝ) < 3)).le]
  have hk0 : 0 < k := by exact_mod_cast pos_of_mul_pos_left hp two_log_pos.le
  lift k to ℕ using hk0.le
  rw [Int.cast_natCast] at hk
  refine ⟨k,n+1,by omega,by omega,?_⟩
  have hy' : y = ((n+1:ℕ):ℝ)*Real.log 3 - (k:ℝ)*Real.log 2 := by linarith
  rwa [hy',← Real.log_pow,← Real.log_pow,Real.exp_sub,
    Real.exp_log (by positivity),Real.exp_log (by positivity)] at hy

end NearCube
