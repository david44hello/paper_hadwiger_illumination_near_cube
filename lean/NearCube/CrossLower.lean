-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.Balance

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem cross_lower {X : Set (Euc n)} (b : Balance K X i) (f : Coords n)
    {L a d S T : ℝ} (hw : d-a ≤ S) (ht : 2*offNorm i f ≤ T)
    (single : ∀ j, let u := b.cov j
      |u i| * L + 0.75 * offNorm i (fun l => u l-u i*f l) -
       0.25*(offNorm i u+|u i| * offNorm i f) ≤
       form u (b.pts j) + max (u i) 0 * (-a) + max (-u i) 0 * d) :
    0.75*b.residue f ≤ b.cost + S - 2*L + 0.25*(b.mass+T) := by
  have habs : ∀ t : ℝ, |t| = max t 0 + max (-t) 0 := by
    intro t
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
  have hmass : (∑ j, |b.cov j i|) = 2 := by
    simp only [habs, Finset.sum_add_distrib, b.positive, b.negative]
    norm_num
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun (j : Fin b.size) _ => single j)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hmass, b.positive, b.negative] at hsum
  unfold Balance.residue Balance.cost Balance.mass
  rw [show (0.75 : ℝ) = 3 / 4 by norm_num,
      show (0.25 : ℝ) = 1 / 4 by norm_num] at hsum ⊢
  linarith only [hsum, hw, ht]

end NearCube
