-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem mixed_box {v t : ℝ} (pl : placed K z r) (hr : 2/3 ≤ r)
    (hx : x ∈ frontier K) (hy : y ∈ K) (hv : 0 < v) (hv' : v ≤ 1) (ht : 0 < t)
    (m : Coords n)
    (hc : ∀ l, |(1-v)*depth w y l + v*depth w z l-depth w x l-t*m l| < v*r) :
    Illuminates K (inward w m) x := by
  let c : Euc n := (1-v) • y + v • z
  have hin : box c (v*r) ⊆ K := by
    intro u hu
    let q : Euc n := v⁻¹ • (u - (1-v) • y)
    have he : (1-v) • y + v • q = u := by
      dsimp only [q]
      rw [smul_smul, mul_inv_cancel₀ hv.ne', one_smul, add_comm, sub_add_cancel]
    have hq : q ∈ box z r := by
      intro l
      have hcoord : u l - c l = v * (q l - z l) := by
        rw [← he]
        change ((1-v) * y l + v * q l) - ((1-v) * y l + v * z l) =
          v * (q l - z l)
        ring
      have h : |u l - c l| ≤ v*r := hu l
      rw [hcoord, abs_mul, abs_of_pos hv] at h
      exact le_of_mul_le_mul_left h hv
    have hmem := pl.1.convex hy (pl.2.1 hq) (sub_nonneg.mpr hv') hv.le
      (sub_add_cancel 1 v)
    rw [he] at hmem
    exact hmem
  refine step_box (w := w) (m := m) hin hx ht ?_
  intro l
  have hd : depth w c l = (1-v) * depth w y l + v * depth w z l := by
    change 1 - signedVertex w l * ((1-v) * y l + v * z l) =
      (1-v) * (1 - signedVertex w l * y l) + v * (1 - signedVertex w l * z l)
    ring
  rw [hd]
  exact hc l

end NearCube
