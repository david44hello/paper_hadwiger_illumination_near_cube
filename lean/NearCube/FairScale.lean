-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FairArray
public import NearCube.FairSelect
public import NearCube.SamplerLaw

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

variable {w u : Word m} {S : Finset (Word m)} {h c β : ℝ}

theorem fair_scale (hh : 0 < h) (hw : fairWindow a h L t Y) (hmesh : (1:ℝ)/N ≤ h)
    (hc : |meshCost Y V - totalMean t Y| ≤ h*m) :
    Real.exp (-t * (meshCost Y V - m/N)) ≤
      Real.exp (-(m*(h*h))) * 2^m * tiltZ t^m := by
  obtain ⟨ht,_,u,hu,hm⟩ := hw
  have h1 : (u+h)*m ≤ meshCost Y V - m/N := by
    have hn := mul_le_mul_of_nonneg_left hmesh (Nat.cast_nonneg (α := ℝ) m)
    rw [← mul_div_assoc,mul_one] at hn
    linarith [(abs_le.mp hc).1]
  have h2 := tilt_gap hh ht.1 (le_refl (u+h)) hh hu
  calc
    _ ≤ Real.exp (-t * ((u+h)*m)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h1 (neg_nonpos.mpr (hh.le.trans ht.1)))
    _ = Real.exp (-t * (u+h))^m := by rw [← Real.exp_natCast_mul]; congr 1; ring
    _ ≤ _ := by
      apply (pow_le_pow_left₀ (Real.exp_pos _).le h2 m).trans_eq
      rw [mul_pow,mul_pow,← Real.exp_natCast_mul,mul_neg,mul_comm ((2:ℝ)^m)]

theorem fair_untilt (hm : 0 < m) (hN : 0 < N) (hh : 0 < h)
    (hw : fairWindow a h L t Y) (hmesh : (1:ℝ)/N ≤ h)
    (hc : |meshCost Y V - totalMean t Y| ≤ h*m) :
    fairMass t Y V ≤ Real.exp (-(m*(h*h))) * Real.exp 1 * ((L+2)*m) *
      (2^m * sampleLaw L V) := by
  have ht := hh.le.trans hw.1.1
  have hs := fair_scale hh hw hmesh hc
  apply (mul_le_mul_iff_right₀ (pow_pos (mesh_pos ht) m)).mp
  refine (fair_product hN ht Y V).trans ?_
  refine (mul_le_mul hs (sample_bound hm hN ht hw.1.2 V) (base_mass_nonneg ht _)
    ((Real.exp_pos _).le.trans hs)).trans_eq ?_
  ring

end NearCube
