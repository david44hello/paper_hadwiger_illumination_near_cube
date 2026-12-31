-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

theorem two_log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem three_log_dense :
    DenseRange (fun b : ℕ => b • (↑(Real.log 3) : AddCircle (Real.log 2))) := by
  haveI : Fact (0 < Real.log 2) := ⟨two_log_pos⟩
  apply denseRange_zsmul_iff_nsmul.mp
  apply AddCircle.denseRange_zsmul_iff.mpr
  let x := (↑(Real.log 3) : AddCircle (Real.log 2))
  change addOrderOf x = 0
  by_contra hb
  have h : (↑(addOrderOf x • Real.log 3) : AddCircle (Real.log 2)) = 0 :=
    (AddCircle.coe_nsmul _).trans (addOrderOf_nsmul_eq_zero x)
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  rw [zsmul_eq_mul,nsmul_eq_mul] at hk
  have hp : 0 < (k:ℝ) * Real.log 2 := hk.symm ▸
    mul_pos (show (0:ℝ) < addOrderOf x by exact_mod_cast Nat.pos_of_ne_zero hb)
      (Real.log_pos (by norm_num))
  have hk0 : 0 < k := by exact_mod_cast pos_of_mul_pos_left hp two_log_pos.le
  lift k to ℕ using hk0.le
  have hk1 : k ≠ 0 := by omega
  rw [Int.cast_natCast,← Real.log_pow,← Real.log_pow] at hk
  have he : (2:ℝ)^k = 3^addOrderOf x :=
    Real.log_injOn_pos (by exact mem_Ioi.mpr (by positivity)) (by exact mem_Ioi.mpr (by positivity)) hk
  have hn : (2:ℕ)^k = 3^addOrderOf x := by exact_mod_cast he
  have heven : Even ((2:ℕ)^k) := even_two.pow_of_ne_zero hk1
  rw [hn] at heven
  have hodd : Odd ((3:ℕ)^addOrderOf x) := (show Odd (3:ℕ) by decide).pow
  obtain ⟨u,hu⟩ := heven
  obtain ⟨v,hv⟩ := hodd
  omega

end NearCube
