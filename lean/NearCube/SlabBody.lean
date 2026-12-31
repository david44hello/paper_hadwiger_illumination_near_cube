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

theorem slab_body (hw : lightWeights w) (hs : balancedSlabs w S)
    (hb : 0 < b) (hb' : b ≤ 1) :
    IsConvexBody (slabs w S b) ∧ (∀ x, x ∈ slabs w S b ↔ -x ∈ slabs w S b) ∧
      box 0 b ⊆ slabs w S b ∧ slabs w S b ⊆ Q n := by
  have ho : slabs w S b ⊆ Q n := fun _ hx => hx.1
  have hi : box 0 b ⊆ slabs w S b := by
    intro x hx
    refine ⟨box_zero_mono hb' 0 hx,fun a => ?_⟩
    rw [form_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i, w i * b := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul,slabRow,abs_mul,hs.1,mul_one,abs_of_nonneg (hw.1 i)]
        exact mul_le_mul_of_nonneg_left (by simpa using hx i) (hw.1 i)
      _ = b := by rw [← Finset.sum_mul,hw.2.1,one_mul]
  have hQ := (outer_parallelotope n).isConvexBody
  have hn (x : Euc n) (hx : x ∈ slabs w S b) : -x ∈ slabs w S b := by
    constructor
    · intro i
      change |-x i - 0| ≤ 1
      simpa using hx.1 i
    · intro a
      rw [map_neg,abs_neg]
      exact hx.2 a
  refine ⟨⟨?_,?_,(box_body hb (0 : Euc n)).2.2.mono (interior_mono hi)⟩,
    fun x => ⟨hn x,fun h => by simpa using hn _ h⟩,hi,ho⟩
  · intro x hx y hy r t hr ht he
    refine ⟨hQ.convex hx.1 hy.1 hr ht he,fun a => ?_⟩
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg ht]
    apply (add_le_add (mul_le_mul_of_nonneg_left (hx.2 a) hr)
      (mul_le_mul_of_nonneg_left (hy.2 a) ht)).trans
    rw [← add_mul,he,one_mul]
  · refine hQ.isCompact.inter_right (show IsClosed {x | ∀ a, |form (slabRow w S a) x| ≤ b} from ?_)
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_le
      (form (slabRow w S a)).continuous_of_finiteDimensional.abs continuous_const

end NearCube
