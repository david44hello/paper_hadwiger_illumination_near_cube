-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeBounds
public import NearCube.LimitCompact
public import NearCube.NormalsCompact
public import NearCube.NormalsZero
public import NearCube.BalanceExist
public import NearCube.PositiveOutside
public import NearCube.WindowAxis
public import NearCube.EndProject

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {z : Euc n} {w : Word n} {i : Fin n} {A r : ℝ}

theorem window_exists (hn : 2 ≤ n) (P : Representatives K r)
    (pl : placed K z r) (hr : 2/3 ≤ r) (hr' : r < 1)
    (heq : illuminationNumber K = 2^n) (hw : P.tested i w) :
    Nonempty (Window P i w) := by
  obtain ⟨A,h1,h2⟩ := choose_for_test P pl.2.2.1 hr hr' hw
  have h := strip_depth hn P pl hr hr' h1 h2
  have hF : edgeLimits K w z r i A ⊆ frontier K := fun x hx => (h x hx).1
  have hsub := hF.trans pl.1.frontier_subset
  have hdep := fun x hx => (h x hx).2
  have hclose := normal_hull_compact K (edge_limits_closed pl.1 w z r i A)
  have hzero := normal_hull_zero pl.1 hF hclose
    (limits_miss pl hr hr' heq w i h1.1 h1.2.1.le) (by omega)
  obtain ⟨b⟩ := balance_exists hzero (positive_outside pl hr hsub hdep)
  refine ⟨edgeLimits K w z r i A,hsub,?_,window_axis hn P pl hr hr' hw.1 h1 h2,?_,b⟩
  · exact fun x hx l hl => (strip_iff w x l).mpr
      ⟨(depth_in_cube pl.2.2.1 (hsub hx) w l).1,hdep x hx l hl⟩
  intro ht f hf hf'
  let d := P.dep i w
  let c := P.dep i (flipAt w i)
  have hd := (dep_range P pl.2.2.1 hr hr' w i).1
  have hc := (dep_range P pl.2.2.1 hr hr' (flipAt w i) i).1
  have hp : 0 ≤ spare (1-r) d c := by
    unfold spare
    split
    · exact allowance_nonneg _ _ _ hd hc
    · exact le_rfl
  have hm : 0 ≤ spare (1-r) c d := by
    unfold spare
    split
    · exact allowance_nonneg _ _ _ hc hd
    · exact le_rfl
  refine ⟨form f (P.pts (flipAt w i)) - 1.5*spare (1-r) c d,
    form f (P.pts w) + 1.5*spare (1-r) d c, ?_, ?_⟩
  · intro x hx
    have hw' : signedVertex w i = 1 := by
      change (if w i then (1:ℝ) else -1) = 1
      rw [hw.1, if_pos rfl]
    have hfli : signedVertex (flipAt w i) i = -1 := by
      change (if flipAt w i i then (1:ℝ) else -1) = -1
      simp [flipAt, hw.1]
    rcases hx with ha|ha
    · obtain ⟨hu,hl⟩ := end_project P pl hr hr' h1 ht
        (limited_of_cluster hn pl hr hr' h1.1 h1.2.1 ha) ha.2.1
        (outer_depth hn P pl hr hr' h1 ha) hf hf'
      rw [hw'] at hu hl
      dsimp [d,c] at *
      constructor <;> linarith only [hu,hl,hm]
    · have hl' : legalEnd (1-r) (P.dep i (flipAt w i))
          (P.dep i (flipAt (flipAt w i) i)) (2*(1-r)-A) := by rw [flip_twice]; exact h2
      have ht' : P.total i (flipAt w i) ≤ 2*(1-r) := by
        unfold Representatives.total at *
        rw [flip_twice,add_comm]
        exact ht
      obtain ⟨hu,hl⟩ := end_project P pl hr hr' hl' ht'
        (limited_of_cluster hn pl hr hr' h2.1 h2.2.1 ha) ha.2.1
        (outer_depth hn P pl hr hr' hl' ha) hf hf'
      rw [hfli,flip_twice] at hu hl
      dsimp [d,c] at *
      constructor <;> linarith only [hu,hl,hp]
  · have hsp := spare_total (1-r) _ _ hd hc
    unfold Representatives.margin
    dsimp only [d,c]
    linarith only [hsp]

end NearCube
