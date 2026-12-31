-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Ordinary
public import NearCube.OneDim
public import NearCube.Tighten
public import NearCube.Better
public import HadwigerChromatic.Core.PlanarCross

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

theorem distance_le_of_inner (h : IsConvexBody K) {t : ℝ} (ht : 1 ≤ t)
    {G : Euc n ≃ᵃ[ℝ] Euc n} {z : Euc n}
    (hi : box z t⁻¹ ⊆ G '' K) (ho : G '' K ⊆ Q n) :
    cubeDistance K ≤ t := by
  have hlow : BddBelow (distanceFactors K) := ⟨1,fun _ ha => ha.1⟩
  exact csInf_le hlow ⟨ht,G,z,hi,ho⟩

theorem distance_small {z : Euc n} (hi : box z (2/3) ⊆ K) (ho : K ⊆ Q n) :
    cubeDistance K ≤ 3/2 := by
  apply csInf_le (s := distanceFactors K) ⟨1, fun _ ha => ha.1⟩
  refine ⟨by norm_num, AffineEquiv.refl ℝ (Euc n), z, ?_, ?_⟩
  · simpa [show ((3/2 : ℝ)⁻¹) = 2/3 by norm_num] using hi
  · simpa using ho

theorem distance_upper (hK : IsConvexBody K)
    (h : cubeDistance K ∈ distanceFactors K) (hne : cubeDistance K ≤ 3/2) :
    illuminationNumber K ≤ 2^n := by
  obtain ⟨hd,G,z,hi,ho⟩ := h
  have hr : (1/2 : ℝ) < (cubeDistance K)⁻¹ :=
    (lt_inv_comm₀ (by norm_num) (by linarith)).mpr (by norm_num; linarith)
  rw [← illuminationNumber_affine_image K G]
  exact translated_bound (hK.affine_image G) hr hi ho

theorem para_back {G : Euc n ≃ᵃ[ℝ] Euc n} (h : IsParallelotope (G '' K)) :
    IsParallelotope K := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.trans G.symm,?_⟩
  rw [show (e.trans G.symm) '' unitCube n = G.symm '' (e '' unitCube n)
    by rw [Set.image_image]; rfl, he, Set.image_image]
  simp

/-- All that is needed from the trial rows is a normalized strict estimate
at the common representatives. -/
def rowImprovement (n : ℕ) : Prop :=
  ∀ (F : Set (Euc n)) (z : Euc n) (r : ℝ), 2/3 ≤ r → r < 1 →
    placed F z r → illuminationNumber F = 2^n → betterRows F r

theorem near_of_rows (hn : 1 ≤ n) (hK : IsConvexBody K)
    (hmin : cubeDistance K ∈ distanceFactors K)
    (hne : cubeDistance K ≤ 3/2) (gain : rowImprovement n) : hadwiger K := by
  refine ⟨distance_upper hK hmin hne, ?_, IsParallelotope.illuminationNumber hn⟩
  intro heq
  obtain ⟨hd,G,z,hi,ho⟩ := hmin
  have hdpos : 0 < cubeDistance K := by linarith
  have hr : 2/3 ≤ (cubeDistance K)⁻¹ :=
    (le_inv_comm₀ (by norm_num) hdpos).mpr (by norm_num; linarith)
  rcases hd.eq_or_lt with hd | hd
  · have he : G '' K = Q n := by
      rw [← hd, inv_one] at hi
      exact ho.antisymm (by
        have hz : z = 0 := by
          ext i
          let a : Euc n := WithLp.toLp 2 (fun _ => 1)
          have h1 : z + a ∈ box z 1 := by intro j; change |z j + 1 - z j| ≤ 1; simp
          have h2 : z - a ∈ box z 1 := by intro j; change |z j - 1 - z j| ≤ 1; simp
          have h3 := ho (hi h1) i
          have h4 := ho (hi h2) i
          change |z i + 1 - 0| ≤ 1 at h3
          change |z i - 1 - 0| ≤ 1 at h4
          change z i = 0
          linarith [(abs_le.mp h3).2, (abs_le.mp h4).1]
        rw [hz] at hi
        exact hi)
    exact para_back (G := G) (he.symm ▸ outer_parallelotope n)
  have hrpos := inv_pos.mpr hdpos
  obtain ⟨H,u,hp⟩ := tighten hrpos (hK.affine_image G) hi ho
  have hcount : illuminationNumber (H '' (G '' K)) = 2^n := by
    rw [illuminationNumber_affine_image, illuminationNumber_affine_image, heq]
  obtain ⟨L,s,hs,hs',hin,hout⟩ :=
    better_factor hn hp.1 hrpos (gain _ _ _ hr (inv_lt_one_of_one_lt₀ hd) hp hcount)
  have hspos := hrpos.trans hs
  have hfac : s⁻¹ ∈ distanceFactors K := by
    refine ⟨(one_le_inv₀ hspos).mpr hs', (G.trans H).trans L, 0, ?_⟩
    rw [inv_inv, show ((G.trans H).trans L) '' K = L '' (H '' (G '' K)) by
      rw [Set.image_image, Set.image_image]; rfl]
    exact ⟨hin,hout⟩
  have hlow : BddBelow (distanceFactors K) := ⟨1,fun _ ha => ha.1⟩
  exact ((inv_lt_comm₀ hspos hdpos).mpr hs).not_ge (csInf_le hlow hfac) |>.elim

theorem one_dimensional (B : Set (Euc 1)) (hB : IsConvexBody B) : hadwiger B := by
  have hp := one_dim_parallelotope hB
  have hval := hp.illuminationNumber (by decide)
  exact ⟨hval.le, fun _ => hp, fun _ => hval⟩

theorem two_dimensional (B : Set (Euc 2)) (hB : IsConvexBody B) : hadwiger B := by
  obtain ⟨hu,he,_⟩ := levi_planar_illumination hB
  exact ⟨hu,he⟩

end NearCube
