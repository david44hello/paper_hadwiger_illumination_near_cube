-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.FixedControl
public import NearCube.MotionControl

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem endpoint_motion (hK : K ⊆ Q n) (hr : 2/3 ≤ r) (hr' : r < 1)
    (hp : fixedPointAt K w r p) (hx : limited K w r i A x)
    (ha : 0 ≤ A) (ha' : A < 2*(1-r))
    (hchoice : A ≤ 0.101 ∨ A < 2*depth w p i)
    (hzero : depth w p i = 0 ∨ A < 2*depth w p i ∨ A ≤ 0.101) :
    let d := depth w p i
    let H := depth w x i - d
    (H ≥ 0 → ∀ l, l ≠ i →
      |depth w x l-depth w p l| ≤ (H / min (r+d) (r-d+A))*(r-depth w p l)) ∧
    (H < 0 → 2*d ≤ A ∧ A ≤ 0.101 ∧ ∀ l, l ≠ i →
      |depth w x l-depth w p l| ≤ (-H / (r+d-A))*(r-depth w p l)) := by
  intro d H
  have hd : 0 ≤ d := (depth_in_cube hK hp.1 w i).1
  have hdlt : d < r := hp.2.1 i
  have hden : 0 < r + d - A := by
    linarith only [hr, ha', hd]
  have hplus : 0 < r + d := by
    linarith only [hr, hd]
  have hminus : 0 < r - d + A :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hdlt) ha
  have hrev : depth w p i - depth w x i = -H := by
    change d - depth w x i = -(depth w x i - d)
    ring
  have control : ∀ M : ℝ, 0 ≤ M →
      (∀ l, depth w x l - depth w p l ≤ M*(r+depth w p l)) →
      ∀ l, depth w p l - depth w x l ≤ M*(r-depth w p l) := by
    intro M hM hbound
    exact fixed_control hK hr hr' hp hx.1 hM hbound
  constructor
  · intro hH
    let D := min (r+d) (r-d+A)
    have hD : 0 < D := lt_min hplus hminus
    let B := H / D
    have hB : 0 ≤ B := div_nonneg hH hD.le
    have heq : H = B * D := (div_mul_cancel₀ H hD.ne').symm
    have hi : H ≤ B * (r+d) :=
      heq.le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hB)
    have hi' : H ≤ B * (r-d+A) :=
      heq.le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hB)
    have hi'' : depth w p i - depth w x i ≤ B * (r+d-A) := by
      rw [hrev]
      exact (neg_nonpos.mpr hH).trans (mul_nonneg hB hden.le)
    exact (motion_control hK hr hr' hp hx control hB hi hi' hi'' hden ha).2
  · intro hH
    let B := -H / (r+d-A)
    have hB : 0 < B := div_pos (neg_pos.mpr hH) hden
    have hi : H ≤ B * (r+d) :=
      hH.le.trans (mul_nonneg hB.le hplus.le)
    have hi' : H ≤ B * (r-d+A) :=
      hH.le.trans (mul_nonneg hB.le hminus.le)
    have heq : depth w p i - depth w x i = B * (r+d-A) :=
      hrev.trans (div_mul_cancel₀ (-H) hden.ne').symm
    obtain ⟨hfirst, hout⟩ :=
      motion_control hK hr hr' hp hx control hB.le hi hi' heq.le hden ha
    have hcomp : r + d - A ≤ r - d := by
      apply le_of_not_gt
      intro hlt
      exact (mul_lt_mul_of_pos_left hlt hB).not_ge (heq.symm.le.trans hfirst)
    have h2 : 2*d ≤ A := by
      linarith only [hcomp]
    have hsmall : A ≤ 0.101 :=
      hchoice.resolve_right (not_lt_of_ge h2)
    exact ⟨h2, hsmall, hout⟩

end NearCube
