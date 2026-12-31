-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.EdgeChoice

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma far_coord_bound
    (hx : 0 ≤ depth w x j) (hx' : depth w x j ≤ 1/2)
    (hy : 0 ≤ depth w y j) (hy' : depth w y j ≤ 1/2) :
    |x j - y j| ≤ 1/2 := by
  have h : |depth w y j - depth w x j| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith
  have he : depth w y j - depth w x j = reflectAt w (x-y) j := by
    change (1 - signedVertex w j * y j) - (1 - signedVertex w j * x j) =
      signedVertex w j * (x j - y j)
    ring
  rw [he, reflected_abs] at h
  exact h

theorem far_width (P : Representatives K r) (hK : K ⊆ Q n)
    {f : Coords n} (hf : f i = 1)
    (hw : w i = true) {T : ℝ} (ht : 2*offNorm i f ≤ T)
    (hfar : 0.15*(1-r) < P.margin i w) (hr : r < 1) :
    2-(1-r)-0.25*T ≤ form f (P.pts w) - form f (P.pts (flipAt w i)) := by
  have htotal : P.dep i w + P.dep i (flipAt w i) ≤ 1-r := by
    by_contra! h
    rw [Representatives.margin, allowance, if_pos h] at hfar
    linarith
  have hsign : signedVertex w i = 1 := by
    change (if w i then (1 : ℝ) else -1) = 1
    rw [if_pos hw]
  have hdepth : ∀ v : Euc n, depth w v i = 1 - v i := by
    intro v
    change 1 - signedVertex w i * v i = 1 - v i
    rw [hsign, one_mul]
  have hmain : 2-(1-r) ≤ P.pts w i - P.pts (flipAt w i) i := by
    have hop := opposite_depth w (P.pts (flipAt w i)) i
    unfold Representatives.dep at htotal
    rw [hdepth] at htotal hop
    linarith only [htotal, hop]
  have hsum : -(offNorm i f * (1/2)) ≤
      ∑ l ∈ Finset.univ.erase i, f l * (P.pts w l - P.pts (flipAt w i) l) := by
    unfold offNorm
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro l hl
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    have hx := (depth_in_cube hK (P.fixed w).1 w l).1
    have hx' := (P.close w l).1
    have hy := (depth_in_cube hK (P.fixed (flipAt w i)).1 (flipAt w i) l).1
    have hy' := (P.close (flipAt w i) l).1
    rw [equal_depth hli] at hy hy'
    have hd := far_coord_bound hx hx' hy hy'
    have hb := mul_le_mul_of_nonneg_left hd (abs_nonneg (f l))
    rw [← abs_mul] at hb
    exact (abs_le.mp hb).1
  rw [← map_sub, form_apply]
  change 2-(1-r)-0.25*T ≤ ∑ l, f l * (P.pts w l - P.pts (flipAt w i) l)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hf, one_mul]
  linarith only [ht, hmain, hsum]

end NearCube
