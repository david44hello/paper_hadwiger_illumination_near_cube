-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ArrayConcentration
public import NearCube.FairArray

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

variable {w u : Word m} {S : Finset (Word m)} {h c β : ℝ}

theorem fair_concentration (hN : 0 < N) (ht : 0 ≤ t) (hh : 0 < h) (hu : h ≤ 1)
    (Y : Fin m → Mesh N) :
    (∑ V, if h*m < |meshCost Y V - totalMean t Y| then fairMass t Y V else 0) ≤
      2 * Real.exp (-(m*(h/2)^2)) := by
  let P := fun i => fairTilt t (Y i)
  let e := fun i v => cellError (Y i) v - cellMean t (Y i)
  have he (i v) (hv : 0 < P i v) : |e i v| ≤ 1 := by
    obtain ⟨h1,h2⟩ := cell_mean_mem hN ht (Y i)
    have h3 := fair_error hN (fair_allows hv)
    have h4 : 0 ≤ cellError (Y i) v := abs_nonneg _
    unfold e
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hz (i) : ∑ v, P i v * e i v = 0 := by
    simp only [P,e,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,fair_tilt_sum hN ht,
      one_mul,cellMean,sub_self]
  have hf (V) : meshCost Y V - totalMean t Y = arrayCost e V := by
    rw [meshCost,totalMean,← Finset.sum_sub_distrib];rfl
  simp only [hf]
  exact array_concentration (fun i => fair_tilt_nonneg ht (Y i))
    (fun i => fair_tilt_sum hN ht (Y i)) he hz hh hu

theorem fair_decay (hh : 0 < h) (hβ : 0 < β) :
    ∀ᶠ m : ℕ in atTop, 2 * Real.exp (-(m*(h/2)^2)) ≤ β/2 := by
  have hd : Real.exp (-((h/2)^2)) < 1 := Real.exp_lt_one_iff.mpr (by
    exact neg_neg_of_pos (by positivity))
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hd
  filter_upwards [ht.eventually_lt_const (show 0 < β/4 by positivity)] with m hm
  rw [← Real.exp_natCast_mul,mul_neg] at hm
  linarith

end NearCube
