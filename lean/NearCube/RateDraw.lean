-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateGrid
public import NearCube.RateProbability
public import NearCube.WeightedSample

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {R : ℝ}

theorem rate_draw (hm : 11 ≤ m) (hr : rateEnvelope a b R)
    (hL : 0 < L) (hp : Real.exp (-L*(b/2)) ≤ tiltZ L / 2) (hb : 4 ≤ b*m) :
    ∃ U : Finset (Fin m → Mesh (4*m)), meshCode a U ∧
      (U.card:ℝ) ≤ 2^m + (2*sampleFactor L) * (m:ℝ)^3 * Real.log m * R^m + 1 := by
  have hm' : 0 < m := by omega
  have hr' : 0 < R := zero_lt_one.trans_le hr.2.2.1
  have hs := sample_factor_pos hL
  let C := sampleFactor L * (m:ℝ)^2 * R^m
  have hC : 0 < C := by unfold C; positivity
  let r := 2*(m:ℝ)*Real.log m
  have hh : 0 ≤ r := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)))
  let M := ⌈r*C⌉₊
  let G := Finset.univ.filter fun Y : Fin m → Mesh (4*m) => a*m-1 < signCost Y
  have hsize : (G.card:ℝ) < Real.exp (M*C⁻¹) := by
    apply (full_grid_size hm G).trans_le
    rw [Real.exp_le_exp,← div_eq_mul_inv,le_div_iff₀ hC]
    exact Nat.le_ceil _
  let H := fun Y V : Fin m → Mesh (4*m) => meshHits Y V (b*m-1)
  have hmass (Y) (h : Y ∈ G) : C⁻¹ ≤ ∑ V, if H Y V then sampleLaw L V else 0 :=
    rate_probability hm' (by omega) hr hL hp hb (Finset.mem_filter.mp h).2
  obtain ⟨X,hX⟩ := weighted_sample (sample_nonneg L) (sample_total (by omega : 0 < 4*m) L m)
    H hmass hsize
  obtain ⟨U,hU,hu⟩ := mesh_join (by omega) hr.2.1 X
    (fun Y h => hX Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  refine ⟨U,hU,?_⟩
  have h1 : (U.card:ℝ) ≤ 2^m + M := by exact_mod_cast hu
  have h2 : (M:ℝ) < r*C+1 := Nat.ceil_lt_add_one (mul_nonneg hh hC.le)
  unfold r C at h2
  linarith

end NearCube
