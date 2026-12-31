-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

variable {w u : Word m} {S : Finset (Word m)} {h c β : ℝ}

def windowLoss (h L : ℝ) (m : ℕ) :=
  Real.exp (-(m*(h*h))) * Real.exp 1 * ((L+2)*m)

theorem window_loss_nonneg (h : ℝ) (hL : 0 < L) (m : ℕ) :
    0 ≤ windowLoss h L m := by unfold windowLoss; positivity

theorem window_growth (hh : 0 < h) (hL : 0 < L) (hβ : 0 < β) :
    ∀ᶠ m : ℕ in atTop, windowLoss h L m * (500*(m:ℝ)^6) < β/2 := by
  have hbase : 1 < Real.exp (h*h) := Real.one_lt_exp_iff.mpr (by positivity)
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^7 / Real.exp (h*h)^n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt _ hbase
  have hs := hlim.eventually_lt_const (show 0 < β/2/(500*Real.exp 1*(L+2)) by positivity)
  filter_upwards [hs] with m hm
  rw [lt_div_iff₀ (by positivity),← Real.exp_natCast_mul] at hm
  unfold windowLoss
  rw [Real.exp_neg]
  exact lt_of_eq_of_lt (by ring) hm

end NearCube
