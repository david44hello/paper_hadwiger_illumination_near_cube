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

theorem slab_column (hw : lightWeights w) (hs : balancedSlabs w S)
    (hD : ∀ i, adjustment (D i)) (q : Four → ℝ) {y : ℝ} (hy : spread q y)
    (i : Fin n) :
    |testVector S D q i| ≤ mass4 q + 0.445*y ∧
    ((∑ a, |q a| * D i a) = -y → |testVector S D q i| ≤ mass4 q - 0.445*y) := by
  obtain ⟨a,b,h⟩ := hD i
  have hδ (l : Four) : 0 ≤ 1 + 0.445 * D i l := by
    rw [h]; split_ifs <;> norm_num
  have ht : |testVector S D q i| ≤ mass4 q + 0.445 * ∑ a, |q a| * D i a := by
    change |∑ a, q a * testColumn S D i a| ≤ _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [mass4, Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [abs_mul,testColumn,abs_mul,hs.1,abs_of_nonneg (hδ l)]; exact le_of_eq (by ring)
  constructor
  · have he : (∑ l, |q l| * D i l) = |q a| - |q b| := by
      simp [h,mul_sub,mul_ite,Finset.sum_sub_distrib]
    rw [he] at ht
    linarith [hy.2.2 a b]
  · intro hd
    rw [hd] at ht
    linarith

end NearCube
