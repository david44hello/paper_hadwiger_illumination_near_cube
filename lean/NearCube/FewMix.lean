-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RobustCore

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem few_mix (hd : δ ≤ 0.001) (ha : 0.2 ≤ α)
    (hc : scaledCore m α δ ⊆ F) (hf : Convex ℝ F) (hq : q ∈ F)
    (hb : ∀ i, |z i - 0.48*q i| ≤ 0.505)
    (hl : ∑ i, |z i - 0.48*q i| ≤ 0.05*m) (hu : ρ ≤ 0.001) : box z ρ ⊆ F := by
  intro y hy
  let c := (0.52:ℝ)⁻¹ • (y - (0.48:ℝ) • q)
  have hh (i) : |c i| ≤ (0.52:ℝ)⁻¹ * (|z i - 0.48*q i| + 0.001) := by
    change |(0.52:ℝ)⁻¹ * (y i - 0.48*q i)| ≤ _
    rw [abs_mul,abs_of_pos (by norm_num : 0 < (0.52:ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    linarith [abs_sub_le (y i) (z i) (0.48*q i),hy i]
  have hv : c ∈ scaledCore m α δ := by
    apply (scaled_core_iff (show δ < 1 by linarith)).mpr
    constructor
    · intro i
      linarith [hh i,hb i]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hsum
    have h1 : 0.1 ≤ (1-δ)*α := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) m)]
  have hm := hf hq (hc hv) (by norm_num : (0:ℝ) ≤ 0.48) (by norm_num : (0:ℝ) ≤ 0.52)
    (by norm_num)
  unfold c at hm
  rwa [smul_inv_smul₀ (by norm_num : (0.52:ℝ) ≠ 0),add_sub_cancel] at hm

end NearCube
