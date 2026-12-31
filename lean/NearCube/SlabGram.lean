-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SlabData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {w : Coords n} {S : SlabSigns n} {b μ p : ℝ}
  {M : Euc n ≃ₗ[ℝ] Euc n} {D : Fin n → Four → ℝ}

theorem slab_gram (hw : lightWeights w) (hs : balancedSlabs w S)
    (hD : ∀ i, adjustment (D i)) (q : Four → ℝ) {y : ℝ} (hy : spread q y)
    (a : Four) : |form (slabRow w S a) (testVector S D q)| ≤ 0.705 * mass4 q + 0.75*y := by
  let c (l : Four) := ∑ i, w i * S a i * testColumn S D i l
  have hc (l : Four) : |c l| ≤ (if l = a then (1:ℝ) else 0) + 0.455 := by
    let g := ∑ i, w i * S a i * S l i
    let z := ∑ i, w i * S a i * S l i * D i l
    have he : c l = g + 0.445*z := by
      unfold c g z
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold testColumn; ring
    have hz : |z| ≤ 1 := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (le_of_eq hw.2.1)
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_mul,abs_mul,hs.1,hs.1,abs_of_nonneg (hw.1 i),mul_one,mul_one]
      refine mul_le_of_le_one_right (hw.1 i) ?_
      obtain ⟨x,y,h⟩ := hD i
      rw [h]; split_ifs <;> norm_num
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.445)]
    by_cases h : l = a
    · have hg : |g| ≤ 1 := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply le_trans _ (le_of_eq hw.2.1)
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul,abs_mul,hs.1,hs.1,abs_of_nonneg (hw.1 i),mul_one,mul_one]
      rw [if_pos h]; linarith
    · have hg : |g| ≤ 0.01 := hs.2 a l (Ne.symm h)
      rw [if_neg h]; linarith
  have he : form (slabRow w S a) (testVector S D q) = ∑ l, q l * c l := by
    change (∑ i, w i * S a i * ∑ l, q l * testColumn S D i l) = _
    unfold c
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ l, |q l| * ((if l = a then (1:ℝ) else 0) + 0.455) := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hc l) (abs_nonneg _)
    _ = |q a| + mass4 q * 0.455 := by
      simp [mul_add,Finset.sum_add_distrib,mul_ite,← Finset.sum_mul,mass4]
    _ ≤ _ := by linarith [hy.2.1 a]

end NearCube
