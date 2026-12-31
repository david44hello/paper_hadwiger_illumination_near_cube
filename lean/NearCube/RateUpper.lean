-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateDraw
public import NearCube.RateGrowth
public import NearCube.RateList

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {R : ℝ}

theorem envelope_list (hr : rateEnvelope a b R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∃ D : Finset (Euc m), stepList a D ∧
      (D.card:ℝ) ≤ 2^m + C * (m:ℝ)^3 * Real.log m * R^m := by
  have hb := hr.1
  obtain ⟨L,hL,hp⟩ := large_tilt (half_pos hb)
  have hs := sample_factor_pos hL
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨2*sampleFactor L+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (11:ℕ), log_grows,
    ht.eventually (eventually_ge_atTop (4/b))] with m hm hl hm'
  have hd : 4 ≤ b*m := by rw [mul_comm]; exact (div_le_iff₀ hb).mp hm'
  obtain ⟨U,hU,hu⟩ := rate_draw hm hr hL hp hd
  obtain ⟨D,hD,hh⟩ := mesh_to_list (by omega) hU
  have hr' := hr.2.2.1
  refine ⟨D,hD,(Nat.cast_le.mpr hh).trans (hu.trans ?_)⟩
  linarith [power_absorb (by omega) hl hr',one_le_pow₀ (n := m) hr']

theorem upper_full (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∃ D : Finset (Euc m), stepList a D ∧
      (D.card:ℝ) ≤ C * (m:ℝ)^3 * Real.log m * rate a ^m := by
  obtain ⟨C,hC,h⟩ := envelope_list (rate_full ha)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h,log_grows,eventually_ge_atTop (1:ℕ)] with m hm hl hm'
  obtain ⟨D,hD,hu⟩ := hm
  have hr := (rate_max ha).2.1
  exact ⟨D,hD,by linarith [power_absorb hm' hl (show 1 ≤ rate a by linarith),
    pow_le_pow_left₀ (by norm_num) hr m]⟩

theorem upper_strict (ha : alphaStar < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∃ D : Finset (Euc m), stepList a D ∧
      (D.card:ℝ) ≤ 2^m * (1 + Real.exp (-c*m)) := by
  obtain ⟨b,c,hc,hr⟩ := rate_strict ha
  obtain ⟨C,hC,h⟩ := envelope_list hr
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [h,exp_absorb hc hC] with m hm he
  obtain ⟨D,hD,hu⟩ := hm
  exact ⟨D,hD,by linarith⟩

end NearCube
