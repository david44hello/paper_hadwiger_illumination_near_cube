-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeChoice

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {r : ℝ}

def stripCenter (w : Word n) : Euc n := (0.74 : ℝ) • signedVertex w

/-- Bounds required from a single edge. The selected support combination
need not be unique. -/
structure Window (P : Representatives K r) (i : Fin n) (w : Word n) where
  X : Set (Euc n)
  inside : X ⊆ K
  near : ∀ x ∈ X, ∀ l, l ≠ i → |x l - stripCenter w l| ≤ 0.26
  axis : P.margin i w = 0 → ∀ x ∈ X, P.pts (flipAt w i) i ≤ x i ∧ x i ≤ P.pts w i
  projected : P.total i w ≤ 2*(1-r) →
    ∀ f : Coords n, f i = 1 → offNorm i f ≤ 0.41 →
      ∃ a d : ℝ, (∀ x ∈ X, a ≤ form f x ∧ form f x ≤ d) ∧
        d-a ≤ form f (P.pts w) - form f (P.pts (flipAt w i)) + 1.5*P.margin i w
  combo : Balance K X i

theorem strip_iff (w : Word n) (x : Euc n) (l : Fin n) :
    |x l - stripCenter w l| ≤ 0.26 ↔ 0 ≤ depth w x l ∧ depth w x l ≤ 0.52 := by
  change |x l - 0.74 * (if w l then (1:ℝ) else -1)| ≤ 0.26 ↔
    0 ≤ 1 - (if w l then 1 else -1) * x l ∧ 1 - (if w l then 1 else -1) * x l ≤ 0.52
  rw [abs_le]
  split <;> constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem signed_step (w : Word n) (x p : Euc n) (l : Fin n) :
    |x l - p l| = |depth w x l - depth w p l| := by
  change |x l - p l| = |(1 - (if w l then 1 else -1) * x l) -
    (1 - (if w l then 1 else -1) * p l)|
  split
  · simp only [one_mul, sub_sub_sub_cancel_left]
    exact abs_sub_comm _ _
  · congr 1
    ring

theorem edge_length (P : Representatives K r) (i : Fin n) (w : Word n) (hw : w i = true) :
    P.pts w i - P.pts (flipAt w i) i = 2 - P.total i w := by
  have ha := opposite_depth w (P.pts (flipAt w i)) i
  have hd (x : Euc n) : depth w x i = 1 - x i := by
    change 1 - (if w i then 1 else -1) * x i = 1 - x i
    rw [hw, if_pos rfl, one_mul]
  unfold Representatives.total Representatives.dep
  linarith only [ha, hd (P.pts w), hd (P.pts (flipAt w i))]

end NearCube
