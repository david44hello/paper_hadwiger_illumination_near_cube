-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.HalfLabels
public import NearCube.HalfOverflow
public import NearCube.HalfOrdinary
public import NearCube.HalfNeighbor
public import NearCube.HalfEndpoint

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w : Word n} {x : Euc n}

theorem reflected_abs (w : Word n) (x : Euc n) (i : Fin n) :
    |reflectAt w x i| = |x i| := by
  change |(if w i then (1 : ℝ) else -1) * x i| = |x i|
  split <;> simp

theorem reflected_bound (w : Word n) (hx : x ∈ Q n) (i : Fin n) :
    |reflectAt w x i| ≤ 1 := by
  rw [reflected_abs]
  simpa using hx i

theorem trial_shared (i : Fin n) : trial i i = shared i := by
  funext j
  simp [trial, shared]

theorem trial_neighbor (i j : Fin n) (hji : j ≠ i) :
    trial i j = neighbor i j false := by
  funext l
  by_cases hl : l = i
  · simp [trial, neighbor, hl, hji.symm]
  · simp [trial, neighbor, hl, hji]

theorem pin_end (hK : IsConvexBody K) (hout : K ⊆ Q n)
    (hin : thickHalf n 0.29 ⊆ K) (heq : illuminationNumber K = 2^n)
    (w : Word n) (i : Fin n) :
    ∃ x, pinned K w x i ∧ 0.667 ≤ reflectAt w x i := by
  let U := Finset.univ.image (fun A : Finset (Fin n) => inward w (halfEntry i A))
  have hx : ∃ x ∈ frontier K, ∀ A, ¬ Illuminates K (inward w (halfEntry i A)) x := by
    by_contra! h
    have hU : IlluminatesSet K U (frontier K) := by
      intro x hx
      obtain ⟨A,hA⟩ := h x hx
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ A), hA⟩
    exact (half_list_small i w).not_ge (heq ▸
      (show illuminationNumber K ≤ U.card from minLights_le_of_illuminatesSet hU))
  obtain ⟨x, hx, hmiss⟩ := hx
  have hcell := half_list_covers_tests i
    (P := fun m => ¬ Illuminates K (inward w m) x) hmiss
  have hskip : skips (reflectAt w x) i :=
    half_list_covers_tests i (P := fails (reflectAt w x))
      (fun A => overflow_fails hin hx (hmiss A))
  have hb := reflected_bound w (hout (hK.frontier_subset hx))
  have hpos (j : Fin n) (hji : j ≠ i) : 0 ≤ reflectAt w x j := by
    by_contra! h
    exact negative_excluded hb hji h
      (at_most_one_negative hb hskip j hji h) (hskip.2.1 j hji)
  obtain ⟨hi, hj⟩ := endpoint_depth hb (i := i) ⟨hpos,hskip.1,hskip.2.1⟩
  refine ⟨x, ⟨hx, fun l => lt_of_lt_of_le (by norm_num) (hj l), ?_⟩, hi⟩
  intro j
  by_cases hji : j = i
  · rw [hji, trial_shared]
    exact hcell.1
  · rw [trial_neighbor i j hji]
    exact hcell.2.1 j hji false

end NearCube
