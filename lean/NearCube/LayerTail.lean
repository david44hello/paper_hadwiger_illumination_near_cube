-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Sampling

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem layer_tail {ι : Type} (S : Finset ι) (f : ι → ℝ) (hf : ∑ i ∈ S, f i = 0)
    {a : ℝ} (ha : 0 < a) :
    (S.card:ℝ) ^2 * a^2 ≤
      ((S.filter (fun i => f i < a)).card:ℝ) * (S.card * a^2 + ∑ i ∈ S, (f i)^2) := by
  let T := S.filter (fun i => f i < a)
  have he : (S.card:ℝ) * a ≤ ∑ i ∈ T, (a-f i) := by
    calc
      _ = ∑ i ∈ S, (a-f i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul,hf,sub_zero]
      _ ≤ _ := by
        unfold T
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun i hi => ?_
        split <;> linarith
  calc
    _ = ((S.card:ℝ)*a)^2 := (mul_pow _ _ _).symm
    _ ≤ (∑ i ∈ T, (a-f i))^2 := pow_le_pow_left₀ (by positivity) he _
    _ ≤ T.card * ∑ i ∈ T, (a-f i)^2 :=
      sq_sum_le_card_mul_sum_sq (s := T) (f := fun i => a-f i)
    _ ≤ T.card * ∑ i ∈ S, (a-f i)^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (by positivity)
    _ = _ := by
      simp_rw [sub_sq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,Finset.sum_const,
        nsmul_eq_mul,← Finset.mul_sum,hf,mul_zero,sub_zero]

end NearCube
