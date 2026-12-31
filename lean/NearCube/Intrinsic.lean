-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FrameMinimum
public import NearCube.ContainerCoords
public import NearCube.FrameSixteen
public import NearCube.CubeChange

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

/-- In unit coordinates the missing vertices are exactly the missing labels.
Their independent sets are the sets of labels with minimum Hamming distance two. -/
theorem enclosing_frame : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), ∀ d : ℕ,
    denseImage K d → (d:ℝ) ≤ (2:ℝ)^((7205/10000:ℝ)*n) →
    ∃ (P : Set (Euc n)) (G : Euc n ≃ᵃ[ℝ] Euc n),
      uniqueContainer K P ∧ coordinatesOn G P ∧ G '' K ⊆ unitCube n ∧
        (absent (G '' K)).card ≤ d := by
  filter_upwards [rich_signs,eventually_ge_atTop (1:ℕ)] with n hr hn
  intro K d hd hl
  obtain ⟨E,he,hc⟩ := cube_change n
  obtain ⟨G,hg,ha,ho,heq⟩ := unit_from_dense hd he hc
  have hm := rich_container hn ho (hr _ (by rw [heq]; exact (Nat.cast_le.mpr ha).trans hl))
  rw [← he] at hm
  have h1 := container_pull E (frame_volume E) hm
  have hp : G '' (G.symm '' unitCube n) = unitCube n := img_cancel G.symm _
  refine ⟨G.symm '' unitCube n,G,?_,hp,hg,ha⟩
  exact container_pull G (frame_volume G) (by rwa [hp])

/-- Theorem 6.2. The unique enclosing parallelotope and both ends of the
independent-set estimate, in coordinates on that parallelotope. -/
theorem intrinsic : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K →
    centerNear K → (deficit K:ℝ) ≤ (2:ℝ)^((605/1000:ℝ)*n) →
    ∃ (P : Set (Euc n)) (G : Euc n ≃ᵃ[ℝ] Euc n),
      uniqueContainer K P ∧ coordinatesOn G P ∧
      deficit K ≤ (absent (G '' K)).card ∧
      (absent (G '' K)).card ≤ 2 * maxSeparated 2 (absent (G '' K)) ∧
      2 * maxSeparated 2 (absent (G '' K)) ≤ 8 * deficit K ∧
      ∀ H : Euc n ≃ᵃ[ℝ] Euc n, H '' K = K → H '' P = P := by
  filter_upwards [common_affine_large,enclosing_frame,frame_four] with n hc he hf
  intro K hK h hk
  obtain ⟨_,hl,hd⟩ := hc K hK h hk
  have hd' : ((2 * deficit K * hammingVolume n 6 : ℕ):ℝ) ≤ (2:ℝ)^((606/1000:ℝ)*n) := by
    push_cast
    exact hl
  have hl' := hd'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (show (606/1000:ℝ) ≤ 7205/10000 by norm_num) (by positivity)))
  obtain ⟨P,G,hP,hG,ho,ha⟩ := he K _ hd hl'
  obtain ⟨_,h1,h2,h3⟩ := hf _ (hK.affine_image G) ho ((Nat.cast_le.mpr ha).trans hd')
  rw [deficit_invariant] at h1 h3
  exact ⟨P,G,hP,hG,h1,h2,h3,frame_auto hP frame_volume⟩

/-- Theorem 6.3, large dimensions. Both estimates refer to a single enclosure. -/
theorem cross_intrinsic : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K →
    K ⊆ Q n → thickHalf n 0.316 ⊆ K → (deficit K:ℝ) ≤ (2:ℝ)^((72/100:ℝ)*n) →
    ∃ (P : Set (Euc n)) (G : Euc n ≃ᵃ[ℝ] Euc n),
      uniqueContainer K P ∧ coordinatesOn G P ∧
      deficit K ≤ (absent (G '' K)).card ∧
      (absent (G '' K)).card ≤ 32 * deficit K ∧
      ((deficit K:ℝ) ≤ (2:ℝ)^((605/1000:ℝ)*n) →
        (absent (G '' K)).card ≤ 8 * deficit K) := by
  filter_upwards [common_cross_large,enclosing_frame,frame_four,frame_sixteen] with n hc he hf hs
  intro K hK ho hin hk
  obtain ⟨hl,hl',hd⟩ := hc K hK ho hin hk
  have hd' : ((2 * deficit K * hammingVolume n 6 : ℕ):ℝ) ≤ (2:ℝ)^((7205/10000:ℝ)*n) := by
    push_cast
    exact hl
  obtain ⟨P,G,hP,hG,hou,ha⟩ := he K _ hd hd'
  obtain ⟨_,h1,h2,h3⟩ := hs _ (hK.affine_image G) hou ((Nat.cast_le.mpr ha).trans hd')
  rw [deficit_invariant] at h1 h3
  refine ⟨P,G,hP,hG,h1,h2.trans h3,fun h => ?_⟩
  have hsmall : ((2 * deficit K * hammingVolume n 6 : ℕ):ℝ) ≤ (2:ℝ)^((606/1000:ℝ)*n) := by
    push_cast
    exact hl' h
  have ht := (hf _ (hK.affine_image G) hou ((Nat.cast_le.mpr ha).trans hsmall)).2.2.2
  rw [deficit_invariant] at ht
  exact h2.trans ht

end NearCube
