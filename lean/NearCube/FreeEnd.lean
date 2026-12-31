-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x z : Euc n} {i j : Fin n}

private def freeMagnitudes (v : Word n) (z : Euc n) (r : ℝ) (i : Fin n)
    (ε : ℝ) : Coords n :=
  fun l => if l = i then (depth v z l - r) / (1 - ε) + ε ^ 2
    else depth v z l

private lemma free_direction_eq :
    inward w (perturbed w z r i i 0 ε) =
      inward (flipAt w i) (freeMagnitudes (flipAt w i) z r i ε) := by
  unfold inward
  apply congrArg (WithLp.toLp 2 : Coords n → Euc n)
  funext l
  by_cases hl : l = i
  · subst l
    have hs : signedVertex (flipAt w i) i = -signedVertex w i := by
      change (if (flipAt w i) i then (1 : ℝ) else -1) =
        -(if w i then (1 : ℝ) else -1)
      rw [flipAt, Function.update_self]
      cases w i <;> simp
    have hb : 2 - r - depth w z i = depth (flipAt w i) z i - r := by
      linarith only [opposite_depth w z i]
    simp [perturbed, freeMagnitudes, hs, hb, mul_neg, neg_mul] <;> ring
  · have hs : signedVertex (flipAt w i) l = signedVertex w l := by
      change (if (flipAt w i) l then (1 : ℝ) else -1) =
        (if w l then (1 : ℝ) else -1)
      rw [flipAt, Function.update_of_ne hl]
    simp only [perturbed, freeMagnitudes, if_neg hl, sub_zero, hs, equal_depth hl w z]

private lemma free_axis_bound {b d : ℝ} (hp : smallPerturb r ε)
    (hb : b ≤ 2 - r) (hd0 : 0 ≤ d) (hd : d ≤ r + (1 - r) * b) :
    |b - d - (1 - ε) * ((b - r) / (1 - ε) + ε ^ 2)| < r := by
  rcases hp with ⟨hr, hr1, he, _, he100⟩
  have ht : 0 < 1 - ε := by linarith
  have hdb : (1 - r) * b ≤ (1 - r) * (4 / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hr1.le)
  have hsmall : (1 - ε) * ε ^ 2 < 1 / 100 := by
    calc
      (1 - ε) * ε ^ 2 ≤ 1 * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε)
      _ = ε * ε := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left (by linarith) he
      _ < 1 / 100 := by linarith
  have hpos : 0 < (1 - ε) * ε ^ 2 := mul_pos ht (pow_pos he 2)
  rw [mul_add, mul_comm (1 - ε) ((b - r) / (1 - ε)),
    div_mul_cancel₀ _ ht.ne', abs_lt]
  constructor
  · linarith only [hr, hd, hdb, hsmall]
  · linarith only [hd0, hpos]

private lemma free_other_bound {b d : ℝ} (hp : smallPerturb r ε)
    (hb : r ≤ b ∧ b ≤ 2 - r) (hd0 : 0 ≤ d) (hd : d ≤ r + 2 * ε ^ 2) :
    |b - d - (1 - ε) * b| < r := by
  rcases hp with ⟨hr, _, he, _, he100⟩
  have hlow : 2 * ε ^ 2 < ε * b := by
    have h : 2 * ε < b := by linarith [hb.1]
    calc
      2 * ε ^ 2 = ε * (2 * ε) := by ring
      _ < ε * b := mul_lt_mul_of_pos_left h he
  have hu : ε * b ≤ ε * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [hb.2]) he.le
  rw [show b - d - (1 - ε) * b = ε * b - d by ring, abs_lt]
  constructor
  · linarith only [hlow, hd]
  · linarith only [hr, he100, hu, hd0]

theorem serve_opposite (hp : smallPerturb r ε) (hin : box z r ⊆ K)
    (hout : K ⊆ Q n) (hx : x ∈ frontier K) (hxK : x ∈ K)
    (hc : ∀ l, r ≤ depth (flipAt w i) z l ∧ depth (flipAt w i) z l ≤ 2-r)
    (hcell : endpointCell (flipAt w i) z r i ε x) :
    Illuminates K (inward w (perturbed w z r i i 0 ε)) x := by
  rw [free_direction_eq]
  have ht : 0 < 1 - ε := by linarith only [hp.2.2.2.2]
  refine step_box hin hx ht ?_
  intro l
  have hd0 := (depth_in_cube hout hxK (flipAt w i) l).1
  by_cases hl : l = i
  · subst l
    simp only [freeMagnitudes, if_pos rfl]
    exact free_axis_bound hp (hc i).2 hd0 hcell.1
  · simp only [freeMagnitudes, if_neg hl]
    exact free_other_bound hp (hc l) hd0 (hcell.2 l hl)

end NearCube
