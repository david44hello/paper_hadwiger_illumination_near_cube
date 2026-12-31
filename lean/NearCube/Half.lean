-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.HalfMiss
public import NearCube.HalfScale
public import NearCube.HalfShare
public import NearCube.CornerHull
public import NearCube.Ordinary
public import NearCube.Examples

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

theorem pinned_unique (hK : IsConvexBody K) (hout : K ⊆ Q n)
    (hin : thickHalf n 0.29 ⊆ K) {w : Word n} {x y : Euc n} {i j : Fin n}
    (hx : pinned K w x i) (hy : pinned K w y j) : x = y := by
  have ub {z : Euc n} (hz : z ∈ frontier K) (l : Fin n) :
      reflectAt w z l ≤ 1 :=
    (le_abs_self _).trans (reflected_bound w (hout (hK.frontier_subset hz)) l)
  by_cases heq : reflectAt w x = reflectAt w y
  · ext l
    have hl := congrFun heq l
    have hne : signedVertex w l ≠ 0 := by
      change (if w l then (1:ℝ) else -1) ≠ 0
      split <;> norm_num
    exact mul_left_cancel₀ hne hl
  obtain ⟨A,B,s,k,hor,hs,hs',he,hb⟩ :=
    scale_pair (fun l => ⟨hx.2.1 l, ub hx.1 l⟩) (fun l => ⟨hy.2.1 l, ub hy.1 l⟩) heq
  rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (hx.2.2 k (enter_by_mixing hK hin hx.1 (hK.frontier_subset hy.1)
      hs hs' i k he hb)).elim
  · exact (hy.2.2 k (enter_by_mixing hK hin hy.1 (hK.frontier_subset hx.1)
      hs hs' j k he hb)).elim

/-- Under the half-cube hypothesis equality produces a larger concentric cube.
The argument compares the missed points by convex mixing. -/
theorem half_recenter (hn : 1 ≤ n) (hK : IsConvexBody K)
    (hin : thickHalf n 0.29 ⊆ K) (hout : K ⊆ Q n) (heq : illuminationNumber K = 2^n) :
    box (0 : Euc n) 0.667 ⊆ K := by
  apply box_of_corners (by norm_num) hK.isCompact hK.convex hK.nonempty
  intro w
  obtain ⟨x,hx,_⟩ := pin_end hK hout hin heq w ⟨0,hn⟩
  refine ⟨x,hK.frontier_subset hx.1,?_⟩
  intro i
  obtain ⟨y,hy,hyi⟩ := pin_end hK hout hin heq w i
  rw [pinned_unique hK hout hin hx hy]
  exact hyi

theorem half_of_centered (hn : 1 ≤ n) (hK : IsConvexBody K)
    (hin : thickHalf n 0.29 ⊆ K) (hout : K ⊆ Q n)
    (centered : box (0 : Euc n) (2/3) ⊆ K → hadwiger K) :
    hadwiger K := by
  refine ⟨half_bound hK (by norm_num) hin hout, ?_, IsParallelotope.illuminationNumber hn⟩
  intro heq
  have hbox := half_recenter hn hK hin hout heq
  exact (centered ((box_zero_mono (by norm_num : (2:ℝ)/3 ≤ 0.667) _).trans hbox)).2.mp heq

end NearCube
