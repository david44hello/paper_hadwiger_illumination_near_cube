-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x z : Euc n} {i j : Fin n}

private lemma closed_off_coordinate (i : Fin n) (P : Fin n → Euc n → Prop)
    (h : ∀ j, IsClosed {x | P j x}) :
    IsClosed {x | ∀ j, j ≠ i → P j x} := by
  have heq : {x | ∀ j, j ≠ i → P j x} =
      ⋂ j : {j : Fin n // j ≠ i}, {x | P j.1 x} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun hx j => hx j.1 j.2, fun hx j hj => hx ⟨j, hj⟩⟩
  rw [heq]
  exact isClosed_iInter fun j => h j.1

private lemma continuous_depth_coord (w : Word n) (l : Fin n) :
    Continuous (fun x : Euc n => depth w x l) := by
  change Continuous (fun x : Euc n => 1 - signedVertex w l * x l)
  fun_prop

private lemma closed_endpoint_cell (w : Word n) (z : Euc n) (r : ℝ)
    (i : Fin n) (ε : ℝ) :
    IsClosed {x | endpointCell w z r i ε x} := by
  have hi : IsClosed {x : Euc n | depth w x i ≤ r + (1-r)*depth w z i} :=
    isClosed_le (continuous_depth_coord w i) continuous_const
  have ho : IsClosed {x : Euc n | ∀ l, l ≠ i → depth w x l ≤ r + 2*ε^2} :=
    closed_off_coordinate i (fun l x => depth w x l ≤ r + 2*ε^2)
      (fun l => isClosed_le (continuous_depth_coord w l) continuous_const)
  exact hi.inter ho

private lemma closed_misses_at (K : Set (Euc n)) (w : Word n) (z : Euc n)
    (r : ℝ) (i : Fin n) (A ε : ℝ) :
    IsClosed {x | missesAt K w z r i A ε x} := by
  refine closed_off_coordinate i
    (fun j x => ¬ Illuminates K (inward w (perturbed w z r i j A ε)) x) ?_
  intro j
  exact (isOpen_illuminated_points K (inward w (perturbed w z r i j A ε))).isClosed_compl

theorem cluster_compact (hK : IsConvexBody K) (w : Word n) (z : Euc n)
    (r : ℝ) (i : Fin n) (A : ℝ) : IsCompact (cluster K w z r i A) := by
  have hf : IsClosed (frontier K) := isClosed_frontier
  have hc : IsClosed (cluster K w z r i A) :=
    hf.inter ((closed_endpoint_cell w z r i 0).inter
      ((closed_misses_at K w z r i A 0).inter
        (closed_misses_at K (flipAt w i) z r i (2*(1-r)-A) 0)))
  exact hK.isCompact.of_isClosed_subset hc (fun _ hx => hK.frontier_subset hx.1)

theorem edge_limits_closed (hK : IsConvexBody K) (w : Word n) (z : Euc n)
    (r : ℝ) (i : Fin n) (A : ℝ) : IsCompact (edgeLimits K w z r i A) := by
  exact (cluster_compact hK w z r i A).union
    (cluster_compact hK (flipAt w i) z r i (2*(1-r)-A))

end NearCube
