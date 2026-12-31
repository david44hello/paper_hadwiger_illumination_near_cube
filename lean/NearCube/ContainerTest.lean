-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ContainerPull

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open MeasureTheory

variable {n : ℕ} {K : Set (Euc n)}

theorem container_of_det (ho : K ⊆ Q n)
    (hvol : ∀ (G : Euc n ≃ᵃ[ℝ] Euc n) (S : Set (Euc n)),
      volume (G '' S) = ENNReal.ofReal |(frameMatrix G).det| * volume S)
    (hdet : ∀ G : Euc n ≃ᵃ[ℝ] Euc n, G '' K ⊆ Q n →
      |(frameMatrix G).det| ≤ 1 ∧ (|(frameMatrix G).det| = 1 → G '' Q n = Q n)) :
    uniqueContainer K (Q n) := by
  refine ⟨ho,outer_parallelotope n,?_⟩
  intro R hs hp hn
  have hR := hp.isConvexBody
  obtain ⟨F,hF⟩ := hp
  obtain ⟨E,hE⟩ := outer_parallelotope n
  let G := F.symm.trans E
  have hg : G '' R = Q n := by
    have hv : G '' R = E '' (F.symm '' R) := (Set.image_image E F.symm R).symm
    rwa [hv,← hF, img_cancel]
  obtain ⟨hd,he⟩ := hdet G ((Set.image_mono hs).trans_eq hg)
  have hlt : |(frameMatrix G).det| < 1 := by
    refine lt_of_le_of_ne hd fun hh => hn ?_
    have ht := congrArg (Set.image G.symm) (hg.trans (he hh).symm)
    simpa only [img_cancel] using ht
  have hpos := Measure.measure_pos_of_nonempty_interior volume hR.2.2
  have hf := hR.isCompact.measure_lt_top (μ := volume)
  calc
    volume (Q n) = ENNReal.ofReal |(frameMatrix G).det| * volume R := by
      rw [← hvol,hg]
    _ < 1 * volume R := by
      apply ENNReal.mul_lt_mul_left hpos.ne' hf.ne
      exact ENNReal.ofReal_lt_one.mpr hlt
    _ = volume R := one_mul _

end NearCube
