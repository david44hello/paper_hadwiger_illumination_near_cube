-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.Window
public import NearCube.OppositeProjection
public import NearCube.ProjectionError

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem end_project (P : Representatives K r) (pl : placed K z r)
    (hr : 2/3 ≤ r) (hr' : r < 1)
    (hleg : legalEnd (1-r) (P.dep i w) (P.dep i (flipAt w i)) A)
    (ht : P.total i w ≤ 2*(1-r))
    (hl : limited K w r i A x)
    (hcell : endpointCell w z r i 0 x)
    (hdep : ∀ l, l ≠ i → depth w x l ≤ 0.52)
    {f : Coords n} (hf : f i = 1) (hf' : offNorm i f ≤ 0.41) :
    signedVertex w i * (form f x - form f (P.pts w)) ≤
      1.5*spare (1-r) (P.dep i w) (P.dep i (flipAt w i)) ∧
    0 ≤ signedVertex w i * (form f x - form f (P.pts (flipAt w i))) := by
  have hK : K ⊆ Q n := pl.2.2.1
  have hp0 (l : Fin n) : 0 ≤ depth w (P.pts w) l :=
    (depth_in_cube hK (P.fixed w).1 w l).1
  have hd : 0 ≤ depth w (P.pts w) i := hp0 i
  have hc : 0 ≤ P.dep i (flipAt w i) :=
    (depth_in_cube hK (P.fixed (flipAt w i)).1 (flipAt w i) i).1
  have ha : depth w (P.pts w) i ≤ A := hleg.2.2.1 ht
  have hs : 0 ≤ spare (1-r) (P.dep i w) (P.dep i (flipAt w i)) := by
    unfold spare
    split
    · exact allowance_nonneg _ _ _ hd hc
    · exact le_rfl
  have hchoice : A ≤ 0.101 ∨ A < 2*depth w (P.pts w) i := by
    rcases hleg.2.2.2 with h | h
    · exact Or.inr h
    · exact Or.inl h.1
  have hm := endpoint_motion hK hr hr' (P.fixed w) hl hleg.1 hleg.2.1
    hchoice (Or.inr (or_comm.mp hchoice))
  constructor
  · refine motion_projection (w := w) (x := x) (p := P.pts w)
      (H := depth w x i - depth w (P.pts w) i)
      hr hr' hd (P.close w i).1 ha hs ?_ ?_ ?_ hf hf'
    · intro hH l hli
      rw [signed_step w x (P.pts w) l]
      refine (hm.1 hH l hli).trans ?_
      apply mul_le_mul_of_nonneg_left (sub_le_self r (hp0 l))
      exact div_nonneg hH
        (le_min (by linarith only [hr, hd]) (by linarith only [hr, ha]))
    · intro hH
      obtain ⟨h₂, hsmall, hout⟩ := hm.2 hH
      have hsp : depth w (P.pts w) i ≤
          spare (1-r) (P.dep i w) (P.dep i (flipAt w i)) :=
        (hleg.2.2.2.resolve_left (not_lt_of_ge h₂)).2
      refine ⟨hsmall, ?_, ?_⟩
      · rw [neg_sub]
        exact (sub_le_self _ (depth_in_cube hK hl.1 w i).1).trans hsp
      · intro l hli
        rw [signed_step w x (P.pts w) l]
        refine (hout l hli).trans ?_
        apply mul_le_mul_of_nonneg_left (sub_le_self r (hp0 l))
        exact div_nonneg (neg_nonneg.mpr hH.le)
          (by linarith only [hr, hd, hsmall])
    · unfold depth reflectAt
      ring
  · refine opposite_projection (w := w) (x := x) (p := P.pts (flipAt w i))
      hr hr' ?_ ?_ ?_ hf hf'
    · have hz := (center_bounds (by linarith only [hr] : 0 ≤ r)
        pl.2.1 hK w i).2
      calc
        depth w x i ≤ r + (1-r)*depth w z i := hcell.1
        _ ≤ r + (1-r)*(2-r) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hr'.le))
        _ = 1 + (1-r)^2 := by ring
    · linarith only [(P.close (flipAt w i) i).1]
    · intro l hli
      rw [signed_step w x (P.pts (flipAt w i)) l,
        ← equal_depth hli w (P.pts (flipAt w i))]
      have hx0 := (depth_in_cube hK hl.1 w l).1
      have hq0 := (depth_in_cube hK (P.fixed (flipAt w i)).1 (flipAt w i) l).1
      apply abs_le.mpr
      constructor
      · linarith only [hx0, (P.close (flipAt w i) l).1]
      · linarith only [hq0, hdep l hli]

end NearCube
