-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.BoxModel
public import NearCube.MainNear
public import NearCube.LayerGrowth

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

/-- The deficit is a nonnegative difference for every body satisfying (6.1).
The zero case is equivalent to being a parallelotope. -/
theorem near_deficit (hn : 2 ≤ n) (hK : IsConvexBody K) (h : centerNear K) :
    illuminationNumber K + deficit K = 2^n ∧ (deficit K = 0 ↔ IsParallelotope K) := by
  obtain ⟨G,hi,ho⟩ := h
  have hdist : cubeDistance K ≤ 3/2 := by
    apply distance_le_of_inner hK (by norm_num) (G := G) (z := 0) _ ho
    apply Subset.trans _ hi
    apply box_zero_mono
    rw [show ((3/2:ℝ)⁻¹) = 2/3 by norm_num]
    linarith [root_interval.1]
  obtain ⟨hu,he⟩ := distance_theorem (by omega) hK hdist
  unfold deficit
  rw [← he]
  omega

/-- The common affine image with the finite binomial threshold cleared of denominators. -/
theorem common_affine (hn : 2 ≤ n) (hK : IsConvexBody K) (h : centerNear K)
    (hc : (n-1) * (2 * deficit K * hammingVolume n 5) <
      Nat.choose (n-1) ((15*(n-1)-1)/100)) :
    denseImage K (2 * deficit K * hammingVolume n 6) := by
  obtain ⟨G,hi,ho⟩ := h
  have hd : deficit (G '' K) = deficit K := by
    simp only [deficit, illuminationNumber_affine_image]
  obtain ⟨L,hL,hl⟩ := box_frame hn (hK.affine_image G) ho hi (by rwa [hd])
  rw [hd] at hl
  have he : (G.trans L) '' K = L '' (G '' K) := by rw [Set.image_image]; rfl
  refine ⟨G.trans L,?_,?_⟩
  · rwa [he]
  · simpa only [he] using hl

/-- For all large dimensions the explicit deficit threshold suffices. -/
theorem common_affine_large : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K →
    centerNear K → (deficit K : ℝ) ≤ (2:ℝ)^((605/1000:ℝ)*n) →
    (n-1) * (2 * deficit K * hammingVolume n 5) <
        Nat.choose (n-1) ((15*(n-1)-1)/100) ∧
    (2:ℝ) * deficit K * hammingVolume n 6 ≤ (2:ℝ)^((606/1000:ℝ)*n) ∧
    denseImage K (2 * deficit K * hammingVolume n 6) := by
  filter_upwards [structure_growth_strong,
    absorb_volume (show (605/1000:ℝ) < 606/1000 by norm_num) 6,
    eventually_ge_atTop (2:ℕ)] with n h1 h2 hn
  intro K hK h hc
  have hh : 2 * deficit K * hammingVolume n 5 * (n-1) <
      Nat.choose (n-1) ((15*(n-1)-1)/100) := by
    have hh : (2:ℝ) * deficit K * hammingVolume n 5 * (n-1:ℕ) <
        (Nat.choose (n-1) ((15*(n-1)-1)/100) : ℝ) := by
      refine lt_of_le_of_lt ?_ h1.1
      gcongr
    exact_mod_cast hh
  rw [Nat.mul_comm _ (n-1)] at hh
  refine ⟨hh,le_trans ?_ h2,common_affine hn hK h hh⟩
  gcongr

end NearCube
