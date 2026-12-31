-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ArrayBound

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {α : Type} [Fintype α] {m : ℕ} {T : ℝ}
  {X Y : Fin m → α} {P e : Fin m → α → ℝ}

variable {s h : ℝ}

theorem array_concentration (hw : ∀ i v, 0 ≤ P i v) (hn : ∀ i, ∑ v, P i v = 1)
    (hf : ∀ i v, 0 < P i v → |e i v| ≤ 1)
    (hz : ∀ i, ∑ v, P i v * e i v = 0) (hs : 0 < h) (hu : h ≤ 1) :
    (∑ X, if h*m < |arrayCost e X| then arrayMass P X else 0) ≤
      2 * Real.exp (-(m*(h/2)^2)) := by
  let g := fun (s : ℝ) X => if 2*m*s^2 ≤ s*arrayCost e X then arrayMass P X else 0
  have hp : (∑ X, g (h/2) X) ≤ Real.exp (-(m*(h/2)^2)) :=
    array_tail hw hn hf hz (by rw [abs_of_pos (by positivity)]; linarith)
  have hm : (∑ X, g (-(h/2)) X) ≤ Real.exp (-(m*(h/2)^2)) := by
    simpa only [g,neg_sq] using array_tail hw hn hf hz
      (show |-(h/2)| ≤ 1 by rw [abs_neg,abs_of_pos (by positivity)];linarith)
  rw [two_mul]
  apply le_trans _ (add_le_add hp hm)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun X _ => ?_
  have hx : 0 ≤ arrayMass P X := Finset.prod_nonneg fun _ _ => hw _ _
  have hg (s) : 0 ≤ g s X := by unfold g;split <;> linarith
  split
  · rename_i h1
    rcases lt_abs.mp h1 with hd|hd
    · refine le_add_of_le_of_nonneg ?_ (hg _)
      exact (ite_eq_left (show 2*m*(h/2)^2 ≤ h/2*arrayCost e X by
        linarith [mul_le_mul_of_nonneg_left hd.le hs.le])).ge
    refine le_add_of_nonneg_of_le (hg _) ?_
    exact (ite_eq_left (show 2*m*(-(h/2))^2 ≤ -(h/2)*arrayCost e X by
      linarith [mul_le_mul_of_nonneg_left hd.le hs.le])).ge
  exact add_nonneg (hg _) (hg _)

end NearCube
