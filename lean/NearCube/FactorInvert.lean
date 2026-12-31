-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma surjective_of_box_image {t : ℝ} (ht : 1 ≤ t)
    (A : Euc n →L[ℝ] Euc n) (b c : Euc n)
    (hi : box c t⁻¹ ⊆ (fun x => A x + b) '' K) :
    Function.Surjective A.toLinearMap := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hc : c ∈ interior (box c t⁻¹) := by
    apply strict_box_mem_interior
    intro i
    rw [sub_self, abs_zero]
    exact inv_pos.mpr htpos
  obtain ⟨x₀, _, hx₀⟩ := hi (interior_subset hc)
  change A x₀ + b = c at hx₀
  intro y
  have hcont : Continuous (fun s : ℝ => s • y + c) := by
    fun_prop
  have hlim : Tendsto (fun s : ℝ => s • y + c) (𝓝 0) (𝓝 c) := by
    simpa only [zero_smul, zero_add] using hcont.tendsto 0
  have hm : ∀ᶠ v in 𝓝 c, v ∈ box c t⁻¹ :=
    mem_interior_iff_mem_nhds.mp hc
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s :=
    self_mem_nhdsWithin
  obtain ⟨s, hs, hsc⟩ :=
    (hp.and ((hlim.eventually hm).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨x, _, hx⟩ := hi hsc
  change A x + b = s • y + c at hx
  have hsub : A (x - x₀) = s • y := by
    rw [map_sub]
    calc
      A x - A x₀ = (A x + b) - (A x₀ + b) := by abel
      _ = s • y := by rw [hx, hx₀, add_sub_cancel_right]
  refine ⟨s⁻¹ • (x - x₀), ?_⟩
  change A (s⁻¹ • (x - x₀)) = y
  rw [map_smul, hsub, inv_smul_smul₀ hs.ne']

theorem factor_of_continuous {t : ℝ} (ht : 1 ≤ t)
    (A : Euc n →L[ℝ] Euc n) (b c : Euc n)
    (hi : box c t⁻¹ ⊆ (fun x => A x + b) '' K)
    (ho : (fun x => A x + b) '' K ⊆ Q n) :
    t ∈ distanceFactors K := by
  have hsurj : Function.Surjective A.toLinearMap :=
    surjective_of_box_image ht A b c hi
  have hinj : Function.Injective A.toLinearMap := by
    rw [LinearMap.injective_iff_surjective]
    exact hsurj
  let e : Euc n ≃ₗ[ℝ] Euc n :=
    LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩
  have hmap : ∀ v p : Euc n, e (v + p) + b = e v + (e p + b) := by
    intro v p
    rw [map_add, add_assoc]
  let G : Euc n ≃ᵃ[ℝ] Euc n :=
    { toEquiv := e.toEquiv.trans (Equiv.addRight b)
      linear := e
      map_vadd' := by
        intro p v
        exact hmap _ _ }
  exact ⟨ht, G, c, hi, ho⟩

end NearCube
