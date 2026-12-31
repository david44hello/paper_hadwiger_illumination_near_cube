-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateLower
public import NearCube.RateUpper
public import NearCube.RateMinimum
public import NearCube.RateBox
public import NearCube.RateLimit

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {a : ℝ}

/-- Theorem 12.1(a), including the two polynomial factors, the limit and
the exact condition for rate two. -/
theorem universal_rate (ha : 0 < a) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      c * rate a ^m / m ≤ universalCount m a ∧
      (universalCount m a : ℝ) ≤ C * (m:ℝ)^3 * Real.log m * rate a ^m) ∧
    Tendsto (fun m : ℕ => (universalCount m a : ℝ)^((m:ℝ)⁻¹)) atTop (𝓝 (rate a)) ∧
    (rate a = 2 ↔ alphaStar ≤ a) := by
  obtain ⟨c,hc,h⟩ := rate_lower ha
  obtain ⟨C,hC,hu⟩ := upper_full ha
  have hb : ∀ᶠ m : ℕ in atTop, c * rate a ^m / m ≤ universalCount m a ∧
      (universalCount m a : ℝ) ≤ C * (m:ℝ)^3 * Real.log m * rate a ^m := by
    filter_upwards [hu,eventually_gt_atTop (0:ℕ)] with m hm hm'
    obtain ⟨D,he,hD⟩ := universal_minimum hm' ha
    obtain ⟨V,hV,hv⟩ := hm
    exact ⟨(h m hm' D hD).trans_eq (congrArg Nat.cast he),
      (Nat.cast_le.mpr (universal_le_list (step_universal hm' ha hV))).trans hv⟩
  exact ⟨⟨c,C,hc,hC,hb⟩,rate_limit (by linarith [(rate_max ha).2.1] : 0 < rate a) hc hC
    (fun m => universalCount m a) hb,(rate_max ha).2.2⟩

/-- Theorem 12.1(b), uniform in the dimension of the base, with its
strict inequality under the stated size condition. -/
theorem universal_overhead (ha : alphaStar < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      (universalCount m a:ℝ) ≤ (2:ℝ)^m * (1 + Real.exp (-c*m)) ∧
      ∀ d : ℕ, 1 ≤ d → ∀ B : Set (Euc d), IsConvexBody B →
        ∀ K : Set (Euc d × Euc m), IsConvexBody K →
          B ×ˢ truncated m a ⊆ K → K ⊆ B ×ˢ Q m →
          (illuminationNumber K:ℝ) ≤ illuminationNumber B * (2:ℝ)^m * (1 + Real.exp (-c*m)) ∧
          (illuminationNumber B ≤ 2^d - 1 → (d:ℝ) * Real.log 2 ≤ c*m →
            illuminationNumber K < 2^(d+m)) := by
  obtain ⟨c,hc,hu⟩ := upper_strict ha
  have ha' : 0 < a := by linarith [alpha_star_bounds.1]
  refine ⟨c,hc,?_⟩
  filter_upwards [hu,eventually_gt_atTop (0:ℕ)] with m hm hm'
  obtain ⟨D,hD,hh⟩ := hm
  refine ⟨(Nat.cast_le.mpr (universal_le_list (step_universal hm' ha' hD))).trans hh,?_⟩
  intro d hd B hB K hK hi ho
  have h : (illuminationNumber K:ℝ) ≤ illuminationNumber B * (2:ℝ)^m * (1 + Real.exp (-c*m)) := by
    rw [mul_assoc]
    refine (Nat.cast_le.mpr (step_product hd hB hK hi ho hD)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  exact ⟨h,step_strict h⟩

end NearCube
