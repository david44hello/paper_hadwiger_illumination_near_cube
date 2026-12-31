-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateStrip

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {R T : ℝ}

theorem rate_scale (hm : 0 < m) (hN : m ≤ N) (ht : 0 ≤ t) (ht' : t ≤ L)
    (hR : Real.exp (-t*b) ≤ R * tiltZ t) (he : T = b*m-1) :
    Real.exp (-t * (T-1-m/N)) ≤ Real.exp (3*L) * R^m * tiltZ t^m := by
  have hN' := hm.trans_le hN
  have h1 : (m:ℝ)/N ≤ 1 := (div_le_one (by positivity : 0 < (N:ℝ))).mpr (by exact_mod_cast hN)
  rw [mul_assoc,← mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le hR m) (Real.exp_pos _).le)
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp,he]
  nlinarith [mul_le_mul_of_nonneg_left h1 ht]

theorem rate_weight (hm : 0 < m) (hN : m ≤ N) (ht : 0 ≤ t) (ht' : t ≤ L)
    (hR : Real.exp (-t*b) ≤ R * tiltZ t) (he : T = b*m-1)
    (hh : meshBelow t Y T = 1/2) :
    1 ≤ 4 * Real.exp (3*L) * m * R^m * ∑ V, if meshHits Y V T then baseMass t V else 0 := by
  have hp := mesh_pos ht
  have hl := strip_untilt (hm.trans_le hN) ht hh
  have hs := rate_scale hm hN ht ht' hR he
  have hn : 0 ≤ ∑ V, if meshHits Y V T then baseMass t V else 0 :=
    Finset.sum_nonneg fun V _ => by split; exact base_mass_nonneg ht _; exact le_rfl
  apply (mul_le_mul_iff_right₀ (pow_pos hp m)).mp
  rw [mul_one]
  refine hl.trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hn)
  exact le_of_eq (by ring)

end NearCube
