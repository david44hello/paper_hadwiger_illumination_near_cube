-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FactorInvert
public import NearCube.FactorLimit
public import NearCube.FactorBound
public import NearCube.FactorExist

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

/-- Compactness of normalized forward affine maps gives a minimizing frame.
The scale is strictly positive, so the limit map is automatically invertible. -/
theorem attaining_frame (hK : IsConvexBody K) (hne : (distanceFactors K).Nonempty)
    (hbound : ∃ M : ℝ, ∀ (G : Euc n ≃ᵃ[ℝ] Euc n) (c : Euc n),
      c ∈ G '' K → G '' K ⊆ Q n →
      ‖(G.linear.toLinearMap.toContinuousLinearMap : Euc n →L[ℝ] Euc n)‖ ≤ M ∧
      ‖G 0‖ ≤ M ∧ ‖c‖ ≤ M) :
    cubeDistance K ∈ distanceFactors K := by
  have hlo : ∀ t ∈ distanceFactors K, 1 ≤ t := fun _ h => h.1
  have ht : 1 ≤ cubeDistance K := le_csInf hne (fun _ h => h.1)
  obtain ⟨D,_,hd,hmem⟩ := exists_seq_tendsto_sInf hne ⟨1,hlo⟩
  choose G c hi ho using fun j : ℕ => (hmem j).2
  let A : ℕ → Euc n →L[ℝ] Euc n := fun j => (G j).linear.toLinearMap.toContinuousLinearMap
  let b : ℕ → Euc n := fun j => G j 0
  have he (j : ℕ) : (fun x => A j x + b j) = G j := by
    funext x
    change (G j).linear x + G j 0 = G j x
    simpa only [vadd_eq_add, add_zero] using ((G j).map_vadd 0 x).symm
  obtain ⟨M,hM⟩ := hbound
  have hcc (j : ℕ) : c j ∈ G j '' K := by
    refine hi j (fun i => ?_)
    have h := hlo _ (hmem j)
    simp only [sub_self, abs_zero]
    exact inv_nonneg.mpr (by linarith)
  let Z := fun j => (A j,b j,c j)
  have hZ (j : ℕ) : Z j ∈ Metric.closedBall 0 M := by
    obtain ⟨hu,hv,hw⟩ := hM _ _ (hcc j) (ho j)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact max_le hu (max_le hv hw)
  obtain ⟨⟨L,p,q⟩,_,φ,hφ,hlim⟩ := (isCompact_closedBall (0 :
    (Euc n →L[ℝ] Euc n) × Euc n × Euc n) M).tendsto_subseq hZ
  obtain ⟨hi',ho'⟩ := factor_limit hK ht (hd.comp hφ.tendsto_atTop)
    (A ∘ φ) (b ∘ φ) (c ∘ φ) (L := L) (p := p) (q := q)
    hlim.fst_nhds hlim.snd_nhds.fst_nhds hlim.snd_nhds.snd_nhds
    (fun j => by simpa only [Function.comp_apply, he] using hi (φ j))
    (fun j => by simpa only [Function.comp_apply, he] using ho (φ j))
    (fun j => hlo _ (hmem (φ j)))
  exact factor_of_continuous ht L p q hi' ho'

theorem distance_attained (hK : IsConvexBody K) : cubeDistance K ∈ distanceFactors K :=
  attaining_frame hK (factor_nonempty hK) (factor_bound hK)

end NearCube
