-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem box_advance {s : ℝ} (hr : 0 < r) (hu : r ≤ 0.005)
    (hf : Convex ℝ F) (hq : q ∈ F) (he : ∀ i, |q i - z i| ≤ ρ)
    (hρ : 0 ≤ ρ) (hx : box ((1+r/8) • x - (r/8) • z - s • d) (2*ρ) ⊆ F) :
    box (x - (s/(1+r/8)) • d) ρ ⊆ F := by
  intro y hy
  let σ := r/8
  have hs : 0 < σ := by unfold σ;positivity
  have hs' : σ ≤ 1/2 := by unfold σ;linarith
  have hp : 0 < 1+σ := by positivity
  have h' : (1+σ) • y - σ • q ∈ F := by
    apply hx
    intro i
    have hy' : |y i - (x i - s/(1+σ)*d i)| ≤ ρ := hy i
    change |(1+σ)*y i - σ*q i - ((1+σ)*x i - σ*z i - s*d i)| ≤ 2*ρ
    rw [show (1+σ)*y i - σ*q i - ((1+σ)*x i - σ*z i - s*d i) =
        (1+σ)*(y i - (x i - s/(1+σ)*d i)) + σ*(z i - q i) by field_simp;ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hs,abs_sub_comm (z i)]
    nlinarith [he i]
  have hm := hf h' hq (inv_nonneg.mpr hp.le) (div_nonneg hs.le hp.le)
    (show (1+σ)⁻¹ + σ/(1+σ) = 1 by field_simp)
  rwa [smul_sub,inv_smul_smul₀ hp.ne',smul_smul,← div_eq_inv_mul,sub_add_cancel] at hm

end NearCube
