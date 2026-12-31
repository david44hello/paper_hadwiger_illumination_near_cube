-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FarHalfBudget
public import NearCube.FarHalfTrace
public import NearCube.CompactFrame

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

theorem half_distance_upper (h : halfBand K) : cubeDistance K ≤ 2 := by
  apply csInf_le (s := distanceFactors K) ⟨1, fun _ ha => ha.1⟩
  refine ⟨by norm_num,AffineEquiv.refl ℝ (Euc n),0,?_,?_⟩
  · simpa [one_div] using h.box_subset
  simpa using h.2.trans inter_subset_left

/-- Proposition 5.1, finite bound. The estimate holds even for r above n. -/
theorem half_distance_bound (hn : 0 < n) (hK : IsConvexBody K) (h : halfBand K)
    (hr : 0 < r) :
    (cubeDistance K)⁻¹ ≤ 1/2 + (2:ℝ)^r/n + 2/r := by
  obtain ⟨hd,G,z,hi,ho⟩ := distance_attained hK
  have hp : 0 < (cubeDistance K)⁻¹ := inv_pos.mpr (by linarith)
  have ht := trace_bound h ho hr (inverse_mass h hi hp) (inverse_excess h hi hp)
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < n by positivity)).mp
  exact ht.trans_eq (by field_simp)

/-- Uniform convergence to distance two in Proposition 5.1. -/
theorem half_distance_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K → halfBand K →
      |cubeDistance K - 2| < ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt (16/ε)
  have hr' : 0 < r := by exact_mod_cast (show (0:ℝ) < r from lt_trans (by positivity) hr)
  have ha : (2:ℝ)/r < ε/8 := (div_lt_iff₀ (by positivity)).mpr (by
    linarith [(div_lt_iff₀ he).mp hr])
  obtain ⟨N,hN⟩ := exists_nat_gt (8*(2:ℝ)^r/ε)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
  intro K hK h
  have hb : (2:ℝ)^r/n < ε/8 := (div_lt_iff₀ (by positivity)).mpr (by
    linarith [(div_lt_iff₀ he).mp (hN.trans_le (by exact_mod_cast hn : (N:ℝ) ≤ n))])
  have hd := (distance_attained hK).1
  have hd' := half_distance_upper h
  have hpos : 0 < cubeDistance K := by linarith
  have hu : (cubeDistance K)⁻¹ < 1/2 + ε/4 :=
    (half_distance_bound hn' hK h hr').trans_lt (by linarith)
  rw [abs_of_nonpos (by linarith : cubeDistance K - 2 ≤ 0)]
  have hmul := mul_lt_mul_of_pos_left hu hpos
  rw [mul_inv_cancel₀ hpos.ne'] at hmul
  nlinarith

end NearCube
