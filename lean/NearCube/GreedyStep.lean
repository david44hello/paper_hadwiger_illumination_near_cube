-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GreedyRisk
public import NearCube.WeightedPick
public import NearCube.FairTarget

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

variable {w u : Word m} {S : Finset (Word m)} {h c β : ℝ}

variable {G : Finset (Fin m → Mesh N)} {C : Finset (Word m)}

def missRisk (a L : ℝ) (G : Finset (Fin m → Mesh N)) (S : Finset (Word m)) :=
  ∑ Y ∈ G, centerRisk (sideSuccess a L Y) S

def unsolvedGrid (a : ℝ) (G : Finset (Fin m → Mesh N)) (w : Word m) (A : Levels m N) :=
  G.filter fun Y => ¬sideHit a Y w A

theorem miss_average (hN : 0 < N) (a L : ℝ) (G : Finset (Fin m → Mesh N))
    (S : Finset (Word m)) (w : Word m) :
    (∑ A, levelLaw L w A * missRisk a L (unsolvedGrid a G w A) S) =
      ∑ Y ∈ G, (1 - sideSuccess a L Y w) * centerRisk (sideSuccess a L Y) S := by
  simp only [missRisk,unsolvedGrid,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← level_total hN L w,sideSuccess,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases he : sideHit a Y w A <;> simp [he]

theorem miss_step (hN : 0 < N) (hs : S.Nonempty) (a L : ℝ) (G : Finset (Fin m → Mesh N)) :
    ∃ w ∈ S, ∃ A, missRisk a L (unsolvedGrid a G w A) (outsideFour S w) ≤ missRisk a L G S := by
  let R := fun w => ∑ Y ∈ G, (1-sideSuccess a L Y w) *
    centerRisk (sideSuccess a L Y) (outsideFour S w)
  have hh : (∑ w ∈ S, R w) ≤ ∑ _w ∈ S, missRisk a L G S := by
    unfold R missRisk
    rw [Finset.sum_comm,Finset.sum_comm (s := S)]
    exact Finset.sum_le_sum fun Y _ => center_risk_average (side_success_mem hN a L Y) S
  have hw : ∃ w ∈ S, R w ≤ missRisk a L G S := by
    by_contra! hn
    exact hh.not_gt (Finset.sum_lt_sum_of_nonempty hs hn)
  obtain ⟨w,hw,he⟩ := hw
  refine ⟨w,hw,weighted_pick (level_nonneg L w) (level_total hN L w) ?_⟩
  rw [miss_average hN]
  exact he

end NearCube
