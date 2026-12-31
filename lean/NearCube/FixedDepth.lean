-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Translation

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma fixed_depth_scale {M : ℝ} (hr : 2/3 ≤ r) (hr' : r < 1)
    (hM : 4*(1-r)/(2+r) < M) (hMr : M < r) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 2*(1-r)*t ≤ M ∧ M ≤ r*t ∧
      2*(1-t) < r*t := by
  have hr0 : 0 < r := by linarith
  rcases le_total (2*(1-r)) M with h | h
  · refine ⟨1, zero_lt_one, le_rfl, ?_, ?_, ?_⟩ <;> linarith
  · have he : 0 < 2*(1-r) := by linarith
    have hd : 0 < 2+r := by linarith
    let t := M / (2*(1-r))
    have hlo : 2/(2+r) < t := by
      change 2/(2+r) < M/(2*(1-r))
      apply (div_lt_div_iff₀ hd he).2
      linarith only [(div_lt_iff₀ hd).mp hM]
    have ht0 : 0 < t :=
      (div_pos (by norm_num : (0 : ℝ) < 2) hd).trans hlo
    have ht1 : t ≤ 1 := by
      change M/(2*(1-r)) ≤ 1
      apply (div_le_iff₀ he).2
      linarith only [h]
    have heq : 2*(1-r)*t = M := by
      rw [mul_comm (2*(1-r)) t]
      exact div_mul_cancel₀ M he.ne'
    refine ⟨t, ht0, ht1, heq.le, ?_, ?_⟩
    · calc
        M = 2*(1-r)*t := heq.symm
        _ ≤ r*t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
    · linarith only [(div_lt_iff₀ hd).mp hlo]

theorem fixed_depth (hK : K ⊆ Q n) (ht : tight K) (hr : 2/3 ≤ r) (hr' : r < 1)
    (hp : fixedPointAt K w r p) :
    ∀ l, depth w p l ≤ 4*(1-r)/(2+r) ∧ depth w p l ≤ 1/2 := by
  intro l
  have hd : 0 < 2+r := by linarith
  have hhalf : 4*(1-r)/(2+r) ≤ 1/2 := by
    apply (div_le_iff₀ hd).2
    linarith
  suffices h : depth w p l ≤ 4*(1-r)/(2+r) from ⟨h, h.trans hhalf⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n)) (depth w p) ⟨l, Finset.mem_univ l⟩
  have hmax : ∀ k, depth w p k ≤ depth w p j :=
    fun k => hj k (Finset.mem_univ k)
  refine (hmax l).trans ?_
  apply le_of_not_gt
  intro hM
  obtain ⟨t, ht0, ht1, hlo, hhi, hgap⟩ :=
    fixed_depth_scale hr hr' hM (hp.2.1 j)
  obtain ⟨y, hy, hyj⟩ := depth_at_facet ht w j
  refine hp.2.2 j y hy t ht0 ht1 ?_ ?_ ?_
  · simpa only [hyj, mul_zero, sub_zero] using hlo
  · simpa only [hyj, mul_zero, sub_zero] using hhi
  · intro k hk
    simp only [if_neg hk, zero_sub, zero_add]
    obtain ⟨hy0, hy2⟩ := depth_in_cube hK hy w k
    have hp0 := (depth_in_cube hK hp.1 w k).1
    have hsub : 0 ≤ 1-t := sub_nonneg.mpr ht1
    constructor
    · linarith only [hgap, hp0, mul_le_mul_of_nonneg_left hy2 hsub]
    · exact (sub_le_self _ (mul_nonneg hsub hy0)).trans ((hmax k).trans hhi)

end NearCube
