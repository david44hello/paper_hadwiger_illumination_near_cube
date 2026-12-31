-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ThreeForce

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {d : ℕ} {K : Set (Prism d)} {B : Set (Euc d)}
  {w : Word 3} {i j : Triple} {s t : ℝ} {a : Coords 3}
  {z : Prism d} {u : Euc d} {x : Euc 3} {f : Prism d →ₗ[ℝ] ℝ}

theorem three_shape (ha : specialForm a i s) (w : Word 3) (y : Euc 3) :
    (coordEval a w y ≤ s*a i ↔ 1 ≤ cornerPlane (flipAt w i) i y) ∧
    (cornerPlane (flipAt w i) i y ≤ 1 → s*a i ≤ coordEval a w y) := by
  obtain ⟨rfl,L,hL,ha⟩ := ha
  have hi : fromCorner (flipAt w i) y i = 1 - fromCorner w y i := by
    cases hw : w i <;> simp [flipAt,fromCorner,hw]
  have he : coordEval a w y = L * (2 - cornerPlane (flipAt w i) i y) := by
    rw [coordEval,cornerPlane,
      ← Finset.add_sum_erase _ (fun l => a l * fromCorner w y l) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fromCorner (flipAt w i) y) (Finset.mem_univ i),hi]
    have he' : (∑ j ∈ Finset.univ.erase i, a j * fromCorner w y j) =
        -L * ∑ j ∈ Finset.univ.erase i, fromCorner (flipAt w i) y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [ha,fromCorner,flipAt,(Finset.mem_erase.mp hj).1]
    rw [he',ha,ite_eq_left rfl]
    ring
  rw [he,ha i,ite_eq_left rfl]
  constructor
  · rw [show 1/2 * (2*L) = L * 1 by ring, mul_le_mul_iff_right₀ hL]
    constructor <;> intro h <;> linarith
  · intro h; nlinarith

theorem three_touch (h : faceHyp 1 B K) (v : Word 3) (i : Triple) :
    ∀ b ∈ B, ∃ y : Euc 3, (b,y) ∈ K ∧ cornerPlane v i y ≤ 1 := by
  intro b hb
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨y,hy,_,hp,hu⟩ := touching_edge h v hb (Ne.symm hj)
  exact ⟨y,hy,hp.trans_le hu⟩

end NearCube
