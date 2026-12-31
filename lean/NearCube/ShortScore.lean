-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortMove

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

def pointScore (H A : Finset (Fin m)) (u : Fin m → ℝ) (i : Fin m) : ℝ :=
  1/2 - (if i ∈ A then 1/2 else 0) - (if i ∈ H then 1/2 else 0) +
    (if i ∈ A ∩ H then 1 else 0) + (if i ∈ H then u i else 0) -
    2 * (if i ∈ A ∩ H then u i else 0)

theorem point_total (H A : Finset (Fin m)) (u : Fin m → ℝ) :
    ∑ i, pointScore H A u i =
      m/2 - (A.card:ℝ)/2 - (H.card:ℝ)/2 + (A ∩ H).card +
        (∑ i ∈ H, u i) - 2 * (∑ i ∈ A ∩ H, u i) := by
  simp only [pointScore,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem short_score (hy : y ∈ unitCube m) (hb : nearby y b) (he : 0 < η) (he' : η < 1/2)
    (hH : H = activeCoords y η) (hv : v ∈ freeCube b (A ∩ H))
    (hu : ∀ i, u i ≤ 1/2 - endpointDist (y i) ∧ 1/2 - endpointDist (y i) ≤ u i + η) (i) :
    pointScore H A u i - 2*η ≤ endpointDist (shortPoint y v A η η i) := by
  by_cases ha : i ∈ A
  · by_cases hi : i ∈ H
    · have ht := short_still (y := y) (v := v) he he' ha
      simp [pointScore,ha,hi]
      linarith [(hu i).2]
    have h0 := short_inside hy hb he he' (v := v) (A := A) (by rwa [← hH]) i
    simp only [pointScore,if_pos ha,if_neg hi,
      if_neg (show i ∉ A ∩ H from fun h => hi (Finset.mem_inter.mp h).2)]
    apply le_min <;> linarith [h0.1,h0.2]
  have hi := in_free_cube.mp hv i (fun h => ha (Finset.mem_inter.mp h).1)
  have ht := short_move (δ := η) hy hb he he' hi ha
  by_cases hh : i ∈ H
  · simp [pointScore,ha,hh]
    linarith [(hu i).1]
  have h0 : endpointDist (y i) < η := by
    by_contra! h
    exact hh (by rw [hH]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  simp [pointScore,ha,hh]
  linarith

theorem short_core (hm : 1 ≤ m) (hs : 2*k+s+2 ≤ m) (hA : A.card = s)
    (hy : y ∈ unitCube m) (hb : nearby y b) (hH : H = activeCoords y (shortEta m))
    (hu : ∀ i, u i ≤ 1/2 - endpointDist (y i) ∧
      1/2 - endpointDist (y i) ≤ u i + shortEta m)
    (hv : v ∈ freeCube b (A ∩ H)) (ha : A ∩ H ∈ balancedChoices H (H.card/2) u) :
    shortPoint y v A (shortEta m) (shortEta m) ∈ kernelRegion m k := by
  obtain ⟨he,he',heq⟩ := short_eta hm
  refine ⟨short_inside hy hb he he' (by rwa [← hH]),?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    short_score hy hb he he' hH hv hu i)
  rw [Finset.sum_sub_distrib,point_total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hh
  obtain ⟨hx,hbal⟩ := Finset.mem_filter.mp ha
  have hac := (Finset.mem_powersetCard.mp hx).2
  have hnum : (2:ℝ)*k + A.card + H.card + 1 ≤ (m:ℝ) + 2*(A ∩ H).card := by
    exact_mod_cast (show 2*k + A.card + H.card + 1 ≤ m + 2*(A ∩ H).card by omega)
  linarith

end NearCube
