-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ExceptionShift
public import NearCube.CompactTilt

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

variable {x : Euc n} {b : ℕ} {δ : ℝ}

theorem ray_tie (hl : smallLoss K b) (hx : x ∈ frontier K)
    {f : Euc n →ₗ[ℝ] ℝ} (hf : IsOutwardNormal K x f) (he : f (cubeCorner c) = f x) :
    f (light c ∅ (1/2)) < 0 := by
  obtain ⟨a,ha⟩ := support_linear_coordinates f
  have hform : f = form a := by
    ext y
    rw [ha,form_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  subst f
  have hn : a ≠ 0 := by
    intro hh
    exact hf.2.1 (by ext y; simp [form_apply,hh])
  have heq : loss a (cubeCorner c) = loss a x := by
    rw [loss,loss,Finset.sum_sub_distrib,Finset.sum_sub_distrib,← form_apply,← form_apply,he]
  refine frame_pairing (v := c) (by norm_num) (by norm_num) (cubeCorner_mem_unitCube c)
    (fun i => by norm_num) (fun i h => (h rfl).elim) hn ?_
  rw [heq]
  exact fun hp => hl x hx a hn hf.2.2 hp ∅ (by simp)

theorem zone_tilt (h : IsConvexBody K) (ho : K ⊆ unitCube n) (hl : smallLoss K b)
    (hs : B ⊆ absent K) (hj : clearAt c B (absent K) j) :
    ∃ d, ∀ x ∈ frontier K ∩ exceptionZone c B, Illuminates K d x := by
  have hf := h.isCompact.of_isClosed_subset isClosed_frontier h.frontier_subset
  apply compact_tilt (u := light c ∅ (1/2)) h (hf.inter_right (zone_closed c B))
    Set.inter_subset_left (clear_ray_ne c j)
  intro x hx f hf
  have hh := ray_test ho hs hj hx.2 hf
  exact ⟨hh.1,fun he => ray_tie hl hx.1 hf (hh.2 he)⟩

end NearCube
