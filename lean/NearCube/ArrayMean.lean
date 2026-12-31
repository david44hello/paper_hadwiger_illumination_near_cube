-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateSwap

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {α : Type} [Fintype α] {m : ℕ} {T : ℝ}
  {X Y : Fin m → α} {P e : Fin m → α → ℝ}

theorem array_marginal (hn : ∀ i, ∑ v, P i v = 1) (i : Fin m) (f : α → ℝ) :
    ∑ X, arrayMass P X * f (X i) = ∑ v, P i v * f v := by
  let G := fun j v => P j v * (if j = i then f v else 1)
  have hX (X) : arrayMass P X * f (X i) = ∏ j, G j (X j) := by
    unfold G arrayMass
    rw [Finset.prod_mul_distrib,Finset.prod_ite_eq']
    simp
  rw [Finset.sum_congr rfl (fun X _ => hX X),← Fintype.prod_sum G]
  rw [Finset.prod_eq_single i]
  · simp [G]
  · intro j _ h
    simp [G,h,hn j]
  simp

theorem array_mean (hn : ∀ i, ∑ v, P i v = 1) (e : Fin m → α → ℝ) :
    ∑ X, arrayMass P X * arrayCost e X = ∑ i, ∑ v, P i v * e i v := by
  simp only [arrayCost,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => array_marginal hn i (e i)

theorem array_mgf (P f : Fin m → α → ℝ) (t : ℝ) :
    (∑ X, arrayMass P X * Real.exp (t * arrayCost f X)) =
      ∏ i, ∑ v, P i v * Real.exp (t * f i v) := by
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun X _ => by
    rw [arrayMass,arrayCost,Finset.mul_sum,Real.exp_sum,Finset.prod_mul_distrib]

end NearCube
