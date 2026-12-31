-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Balance
public import NearCube.EdgeData
public import NearCube.EndpointMotion

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

/-- An edge with depth sum above e needs a trial with no slack.
Otherwise the allowance is the gap at the deeper endpoint. -/
def allowance (e d c : ℝ) : ℝ :=
  if e < d+c then 0 else e - max d c

def spare (e d c : ℝ) : ℝ :=
  if d < c then allowance e d c else 0

def legalEnd (e d c A : ℝ) : Prop :=
  0 ≤ A ∧ A < 2*e ∧ (d+c ≤ 2*e → d ≤ A) ∧
    (A < 2*d ∨ (A ≤ 0.101 ∧ d ≤ spare e d c))

/-- Data for the entire family, in the original coordinates. -/
structure Representatives (K : Set (Euc n)) (r : ℝ) where
  pts : Word n → Euc n
  fixed : ∀ w, fixedPointAt K w r (pts w)
  close : ∀ w l, depth w (pts w) l ≤ 1/2 ∧ depth w (pts w) l ≤ 4*(1-r)/(2+r)

namespace Representatives

variable {K : Set (Euc n)} {r : ℝ} (P : Representatives K r)

def dep (i : Fin n) (w : Word n) := depth w (P.pts w) i

def total (i : Fin n) (w : Word n) := P.dep i w + P.dep i (flipAt w i)

def margin (i : Fin n) (w : Word n) :=
  allowance (1-r) (P.dep i w) (P.dep i (flipAt w i))

def tested (i : Fin n) (w : Word n) : Prop :=
  w i = true ∧ P.margin i w ≤ 0.15*(1-r)

end Representatives

theorem allowance_symm (e d c : ℝ) : allowance e d c = allowance e c d := by
  simp only [allowance, add_comm d c, max_comm d c]

theorem allowance_nonneg (e d c : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c) :
    0 ≤ allowance e d c := by
  unfold allowance
  split
  · exact le_rfl
  · rw [sub_nonneg, max_le_iff]
    constructor <;> linarith

theorem spare_total (e d c : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c) :
    spare e d c + spare e c d ≤ allowance e d c := by
  unfold spare
  rw [allowance_symm e c d]
  have h := allowance_nonneg e d c hd hc
  split <;> split <;> linarith

theorem choices_example : legalEnd (1/3) (1/3) (1/3) (1/3) := by
  norm_num [legalEnd, spare]

end NearCube
