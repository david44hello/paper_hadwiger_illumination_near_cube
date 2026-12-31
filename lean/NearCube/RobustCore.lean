-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshData
public import NearCube.TruncatedBody

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem scaled_core_iff (hd : δ < 1) :
    x ∈ scaledCore m α δ ↔ (∀ i, |x i| ≤ 1-δ) ∧ ∑ i, |x i| ≤ (1-δ)*(α*m) := by
  have hp := sub_pos.mpr hd
  constructor
  · rintro ⟨y,⟨hy,h1⟩,rfl⟩
    constructor
    · intro i
      change |(1-δ)*y i| ≤ _
      rw [abs_mul,abs_of_pos hp]
      exact mul_le_of_le_one_right hp.le (by simpa using hy i)
    simpa only [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hp,← Finset.mul_sum] using
      mul_le_mul_of_nonneg_left h1 hp.le
  rintro ⟨h1,h2⟩
  refine ⟨(1-δ)⁻¹ • x,⟨?_,?_⟩,smul_inv_smul₀ hp.ne' _⟩
  · intro i
    change |(1-δ)⁻¹ * x i - 0| ≤ 1
    rw [sub_zero,abs_mul,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,div_le_one hp]
    exact h1 i
  simp only [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),← Finset.mul_sum]
  rw [← div_eq_inv_mul,div_le_iff₀ hp,mul_comm (α * (m:ℝ))]
  exact h2

theorem core_box (hd : δ < 1)
    (h1 : ∀ i, |x i| + ρ ≤ 1-δ) (h2 : (∑ i, |x i|) + m*ρ ≤ (1-δ)*(α*m)) :
    box x ρ ⊆ scaledCore m α δ := by
  intro y hy
  have hh (i) : |y i| ≤ |x i| + ρ := by
    have h := abs_add_le (y i-x i) (x i)
    rw [sub_add_cancel] at h
    linarith [hy i]
  refine (scaled_core_iff hd).mpr ⟨fun i => (hh i).trans (h1 i),?_⟩
  refine (Finset.sum_le_sum (fun i _ => hh i)).trans ?_
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] using h2

end NearCube
