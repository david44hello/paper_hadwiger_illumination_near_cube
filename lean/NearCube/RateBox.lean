-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.BaseStep
public import NearCube.RateList

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {d m : ℕ} {a c : ℝ} {D : Finset (Euc m)}
  {B : Set (Euc d)} {K : Set (Euc d × Euc m)}

theorem step_product (hd : 1 ≤ d) (hB : IsConvexBody B) (hK : IsConvexBody K)
    (hi : B ×ˢ truncated m a ⊆ K) (ho : K ⊆ B ×ˢ Q m) (hD : stepList a D) :
    illuminationNumber K ≤ illuminationNumber B * D.card := by
  obtain ⟨U,hU,hu⟩ := base_step hd hB
  have hh : IlluminatesSet K (U ×ˢ D) (frontier K) := by
    rintro ⟨b,x⟩ hx
    obtain ⟨hb,hx⟩ := ho (hK.frontier_subset hx)
    obtain ⟨u,hu,hb'⟩ := hu b hb
    obtain ⟨v,hv,hx'⟩ := hD.2 x hx
    refine ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,?_,1,one_pos,?_⟩
    · intro he
      have he' : v = 0 := congrArg Prod.snd he
      exact hD.1 (he' ▸ hv)
    rw [one_smul]
    apply interior_mono hi
    rw [interior_prod_eq]
    exact ⟨hb',hx'⟩
  exact (minLights_le_of_illuminatesSet hh).trans
    ((Finset.card_product _ _).trans_le (Nat.mul_le_mul_right _ hU))

theorem step_strict (h : (illuminationNumber K:ℝ) ≤
    illuminationNumber B * (2:ℝ)^m * (1 + Real.exp (-c*m)))
    (hb : illuminationNumber B ≤ 2^d-1) (hc : (d:ℝ) * Real.log 2 ≤ c*m) :
    illuminationNumber K < 2^(d+m) := by
  have hh : Real.exp (-c*m) ≤ ((2:ℝ)^d)⁻¹ := by
    have he := Real.exp_le_exp.mpr (neg_le_neg hc)
    rw [Real.exp_neg ((d:ℝ)*Real.log 2),Real.exp_natCast_mul,Real.exp_log (by norm_num),← neg_mul] at he
    exact he
  have hp : 1 ≤ (2:ℕ)^d := one_le_pow₀ (by decide)
  have h1 : (illuminationNumber B:ℝ) + 1 ≤ (2:ℝ)^d := by
    exact_mod_cast (show illuminationNumber B + 1 ≤ 2^d by omega)
  have h2 : (illuminationNumber B:ℝ) * Real.exp (-c*m) < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (by positivity))
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  have hu : (illuminationNumber K:ℝ) < (2:ℝ)^(d+m) := by
    apply h.trans_lt
    rw [mul_right_comm,pow_add]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  exact_mod_cast hu

end NearCube
