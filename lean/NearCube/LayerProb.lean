-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Sampling

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem layer_prob {ι : Type} (S : Finset ι) (f : ι → ℝ) (hf : ∑ i ∈ S, f i = 0) :
    (∑ i ∈ S, (f i)^2)^2 ≤
      4 * ((S.filter (fun i => f i ≤ 0)).card : ℝ) * (∑ i ∈ S, (f i)^4) := by
  let L := ∑ i ∈ S, |f i|
  let V := ∑ i ∈ S, (f i)^2
  let T := ∑ i ∈ S, |f i|^3
  let Z := ∑ i ∈ S, (f i)^4
  let B := S.filter (fun i => f i ≤ 0)
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => by positivity
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : L^2 ≤ 4 * B.card * V := by
    have he : L = -2 * ∑ i ∈ B, f i := by
      have hi (i : ι) : |f i| = f i - 2 * (if f i ≤ 0 then f i else 0) := by
        split
        · next h => rw [abs_of_nonpos h]; ring
        · next h => rw [abs_of_pos (not_le.mp h)]; ring
      unfold L B
      simp_rw [hi]
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,hf,← Finset.sum_filter]
      ring
    have hb : (∑ i ∈ B, f i)^2 ≤ B.card * V := by
      apply le_trans (sq_sum_le_card_mul_sum_sq (s := B) (f := f))
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)) (by positivity)
    rw [he]; nlinarith
  have h1 : V^2 ≤ L * T := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (r := fun i => (f i)^2) (f := fun i => |f i|) (g := fun i => |f i|^3)
      (fun i _ => abs_nonneg _) (fun i _ => by positivity) (fun i _ => ?_)
    rw [← pow_succ',← sq_abs (f i)]
    exact le_of_eq (by ring)
  have h2 : T^2 ≤ V * Z := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (r := fun i => |f i|^3) (f := fun i => (f i)^2) (g := fun i => (f i)^4)
      (fun i _ => sq_nonneg _) (fun i _ => by positivity) (fun i _ => ?_)
    rw [← abs_pow,sq_abs]
    exact le_of_eq (by ring)
  change V^2 ≤ 4 * B.card * Z
  rcases hV.eq_or_lt with h | h
  · rw [← h,zero_pow (by decide : 2 ≠ 0)]; positivity
  apply le_of_mul_le_mul_right _ (pow_pos h 2)
  calc
    _ = (V^2)^2 := (sq _).symm
    _ ≤ (L*T)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 _
    _ = L^2*T^2 := mul_pow _ _ _
    _ ≤ (4 * B.card * V)*(V*Z) := mul_le_mul hB h2 (sq_nonneg _) (by positivity)
    _ = _ := by ring

end NearCube
