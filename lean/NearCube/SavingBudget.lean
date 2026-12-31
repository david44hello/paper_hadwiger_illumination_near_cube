-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

variable {t ε γ ρ : ℝ} {F Z : Set (Euc m)}

theorem depth_sum (y : Euc m) (A : Finset (Fin m)) :
    freeDepth y A = (m:ℝ)/2 - A.card/2 - ∑ i, endpointDist (y i) +
      ∑ i ∈ A, endpointDist (y i) := by
  have hcard : (Aᶜ.card:ℝ) + A.card = m := by
    exact_mod_cast (by simp : Aᶜ.card + A.card = m)
  rw [freeDepth,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.sum_add_sum_compl A (fun i => endpointDist (y i))]
  linarith

theorem endpoint_half (u : ℝ) : endpointDist u ≤ 1/2 := by
  unfold endpointDist
  exact min_le_iff.mpr (by by_cases h : u ≤ 1/2; exact Or.inl h; exact Or.inr (by linarith))

theorem endpoint_sum (hH : H.card = k) (hbin : ∀ i ∉ H, y i = 0 ∨ y i = 1)
    (h : ∀ i, endpointDist (y i) ≤ γ) :
    ∑ i, endpointDist (y i) ≤ k*γ := by
  rw [← Finset.sum_subset (Finset.subset_univ H) (fun i _ hi => show endpointDist (y i) = 0 by
    rcases hbin i hi with h|h <;> norm_num [endpointDist,h])]
  exact (Finset.sum_le_sum (fun i (_ : i ∈ H) => h i)).trans_eq (by
    rw [Finset.sum_const,hH,nsmul_eq_mul])

theorem depth_above (hm : 3*k < m) (hy : y ∈ unitCube m) (hH : H.card = k)
    (hbin : ∀ i ∉ H, y i = 0 ∨ y i = 1) (ha : A.card ≤ m-3*k) (hd : 0 < δ) :
    (k:ℝ) < freeDepth y A + A.card*(δ/4) := by
  have h1 := endpoint_sum hH hbin (fun i => endpoint_half (y i))
  have h2 := depth_remove hy A
  rw [depth_sum,Finset.sum_empty,Finset.card_empty,Nat.cast_zero] at h2
  have h3 : 3*(k:ℝ)+A.card ≤ m := by exact_mod_cast (show 3*k + A.card ≤ m by omega)
  by_cases h : A.card = 0
  · have h4 : 3*(k:ℝ) < m := by exact_mod_cast hm
    rw [h,Nat.cast_zero] at h2 ⊢
    linarith
  have h4 : (0:ℝ) < A.card := by positivity
  linarith [mul_pos h4 hd]

theorem depth_sparse (hm : 1 ≤ m) (ha : 2*k+A.card+(activeCoords y (shortEta m)).card < m)
    (hy : y ∈ unitCube m) :
    (k:ℝ) + 1/4 ≤ freeDepth y A := by
  let T := activeCoords y (shortEta m)
  obtain ⟨he,_,heq⟩ := short_eta hm
  have h1 : ∑ i, endpointDist (y i) ≤ (T.card:ℝ)/2 + m*shortEta m := by
    rw [← Finset.sum_add_sum_compl T]
    apply add_le_add
    · exact (Finset.sum_le_sum (fun i (_ : i ∈ T) => endpoint_half (y i))).trans_eq (by
        rw [Finset.sum_const,nsmul_eq_mul]; ring)
    have h2 (i) (hi : i ∈ Tᶜ) : endpointDist (y i) ≤ shortEta m :=
      le_of_not_ge (fun h => Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by simpa using Finset.card_le_univ Tᶜ : Tᶜ.card ≤ m)) he.le
  have h2 := depth_remove hy A
  rw [depth_sum,Finset.sum_empty,Finset.card_empty,Nat.cast_zero] at h2
  have h3 : 2*(k:ℝ)+A.card+T.card+1 ≤ m := by exact_mod_cast ha
  linarith

end NearCube
