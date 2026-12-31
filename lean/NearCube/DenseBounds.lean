-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Structure
public import NearCube.CrossModel
public import NearCube.RichSigns

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

/-- The same frame estimate covers both exponential ranges in Theorem 6.3. -/
theorem common_cross_large : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K →
    K ⊆ Q n → thickHalf n 0.316 ⊆ K → (deficit K : ℝ) ≤ (2:ℝ)^((72/100:ℝ)*n) →
    (2:ℝ) * deficit K * hammingVolume n 6 ≤ (2:ℝ)^((7205/10000:ℝ)*n) ∧
    ((deficit K:ℝ) ≤ (2:ℝ)^((605/1000:ℝ)*n) →
      (2:ℝ) * deficit K * hammingVolume n 6 ≤ (2:ℝ)^((606/1000:ℝ)*n)) ∧
    denseImage K (2 * deficit K * hammingVolume n 6) := by
  filter_upwards [structure_growth_strong,
    absorb_volume (show (72/100:ℝ) < 7205/10000 by norm_num) 6,
    absorb_volume (show (605/1000:ℝ) < 606/1000 by norm_num) 6,
    eventually_ge_atTop (2:ℕ)] with n h1 h2 h3 hn
  intro K hK ho hin hk
  refine ⟨le_trans ?_ h2, fun h => le_trans ?_ h3, cross_frame hn hK ho hin ?_⟩
  · gcongr
  · gcongr
  rw [Nat.mul_comm]
  have hh : (2:ℝ) * deficit K * hammingVolume n 5 * (n-1:ℕ) <
      (Nat.choose (n-1) ((20*(n-1)-1)/100) : ℝ) := by
    refine lt_of_le_of_lt ?_ h1.2
    have hh : (deficit K:ℝ) ≤ (2:ℝ)^((7205/10000:ℝ)*n) :=
      hk.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
    gcongr
  exact_mod_cast hh

theorem deficit_invariant (G : Euc n ≃ᵃ[ℝ] Euc n) (K : Set (Euc n)) :
    deficit (G '' K) = deficit K := by
  simp only [deficit,illuminationNumber_affine_image]

/-- The outer cube has the norming property even in the smallest positive dimension. -/
theorem outer_rich (n : ℕ) : rich (Q n) := by
  intro i u hu
  let v : Word n := fun j => decide (0 ≤ u j)
  have hm (w : Word n) : w ∈ (omissions (Q n))ᶜ := by
    simp only [Finset.mem_compl, omissions, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    intro l
    change |(if w l then (1:ℝ) else -1) - 0| ≤ 1
    cases w l <;> norm_num
  have hv : v i = true := by simp [v,hu]
  refine ⟨v,Finset.mem_filter.mpr ⟨hm _,hv,hm _⟩,?_⟩
  have he : form u (signedVertex v) = ∑ j, |u j| := by
    rw [form_apply]
    apply Finset.sum_congr rfl
    intro j _
    change u j * (if v j then (1:ℝ) else -1) = |u j|
    by_cases h : 0 ≤ u j
    · simp [v,h,abs_of_nonneg h]
    · simp [v,h,abs_of_neg (not_le.mp h)]
  rw [he,← Finset.sum_erase_add _ _ (Finset.mem_univ i),hu,abs_zero,add_zero]
  unfold offNorm
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

end NearCube
