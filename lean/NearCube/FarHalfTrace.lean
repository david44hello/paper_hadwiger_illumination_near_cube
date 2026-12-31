-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FarHalfMean
public import NearCube.FarHalfGeometry

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

def largePart (u : Coords n) (r : ℕ) :=
  Finset.univ.filter (fun j => 1 ≤ (r:ℝ) * |u j|)

theorem large_card (r : ℕ) (hu : ∑ j, |u j| ≤ 1) : (largePart u r).card ≤ r := by
  have h : ((largePart u r).card : ℝ) ≤ r := calc
    _ = ∑ _j ∈ largePart u r, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ largePart u r, (r:ℝ) * |u j| :=
      Finset.sum_le_sum (fun _ hj => (Finset.mem_filter.mp hj).2)
    _ ≤ ∑ j, (r:ℝ) * |u j| := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ => by positivity
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity) hu
  exact_mod_cast h

theorem trace_split (hr : 0 < r) (u v : Coords n) (hv : ∀ j, |v j| ≤ 1) :
    ∑ j, u j * v j ≤ (∑ j ∈ largePart u r, |u j|) + (∑ j, |v j|) / r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  unfold largePart
  rw [Finset.sum_filter,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  apply (le_abs_self _).trans
  rw [abs_mul]
  split
  · exact (mul_le_of_le_one_right (abs_nonneg _) (hv j)).trans
      (le_add_of_nonneg_right (by positivity))
  next h =>
    rw [zero_add,le_div_iff₀ hr']
    nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge h) (abs_nonneg (v j))]

theorem trace_bound (h : halfBand K) (ho : G '' K ⊆ Q n)
    (hr : 0 < r) (hu : ∀ i, ∑ j, |inverseRow G μ i j| ≤ 1)
    (he : ∀ v, ∑ i, signExcess (inverseRow G μ i) v ≤ 1) :
    (n:ℝ)*μ ≤ (n:ℝ)/2 + 2^r + (2*n:ℝ)/r := by
  let U := inverseRow G μ
  have ht (i : Fin n) : μ ≤ (∑ j ∈ largePart (U i) r, |U i j|) +
      (∑ j, |frameMatrix G j i|) / r :=
    (trace_row G μ i).symm.le.trans
      (trace_split hr (U i) (fun j => frameMatrix G j i) (fun j => forward_entry h ho j i))
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_comm
      (f := fun i j => |frameMatrix G j i|)] at hs
  apply hs.trans
  refine add_le_add (total_excess U _ (fun i => large_card r (hu i)) he) ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => forward_mass h ho j)

end NearCube
