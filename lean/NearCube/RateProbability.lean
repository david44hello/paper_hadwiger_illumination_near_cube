-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateMedian
public import NearCube.RateEnvelope
public import NearCube.RateWeight
public import NearCube.SamplerLaw

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {R T : ℝ}

def sampleFactor (L : ℝ) := 4 * Real.exp (3*L) * Real.exp 1 * (L+2)

theorem sample_factor_pos (hL : 0 < L) : 0 < sampleFactor L := by unfold sampleFactor; positivity

theorem rate_probability (hm : 0 < m) (hN : m ≤ N) (hr : rateEnvelope a b R)
    (hL : 0 < L) (hp : Real.exp (-L*(b/2)) ≤ tiltZ L / 2)
    (hb : 4 ≤ b*m) (hY : a*m-1 < signCost Y) :
    (sampleFactor L * (m:ℝ)^2 * R^m)⁻¹ ≤
      ∑ V, if meshHits Y V (b*m-1) then sampleLaw L V else 0 := by
  have hn := hm.trans_le hN
  have hm' : 0 < (m:ℝ) := by positivity
  have h1 : (m:ℝ)/N ≤ 1 := (div_le_one (by positivity : 0 < (N:ℝ))).mpr (by exact_mod_cast hN)
  have h2 : b*m-1 < signCost Y :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hr.2.1 hm'.le) _).trans_lt hY
  obtain ⟨t,ht,he,hgap⟩ := mesh_median hm hn hL hp (by linarith) h2
  have ht' : a-b ≤ 4*t := (mul_le_mul_iff_left₀ hm').mp (by linarith)
  have hR := hr.2.2.2 t ht.1 ht'
  have hw := rate_weight hm hN ht.1 ht.2 hR rfl he
  have hr' := zero_lt_one.trans_le hr.2.2.1
  have hs := sample_factor_pos hL
  rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
  refine hw.trans ?_
  let H := fun V => meshHits Y V (b*m-1)
  have hh : (∑ V, if H V then baseMass t V else 0) ≤
      Real.exp 1 * ((L+2)*m) * ∑ V, if H V then sampleLaw L V else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun V _ => ?_
    split
    · exact sample_bound hm hn ht.1 ht.2 V
    rw [mul_zero]
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
  unfold H sampleFactor
  exact le_of_eq (by ring)

end NearCube
