-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FairMean
public import NearCube.FairActive
public import NearCube.RateCross
public import NearCube.ArrayMean

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

def meshWord (V : Fin m → Mesh N) : Word m := fun i => (V i).1

def fairMass (t : ℝ) (Y V : Fin m → Mesh N) := arrayMass (fun i => fairTilt t (Y i)) V

def sideLaw (t : ℝ) (Y : Fin m → Mesh N) (w : Word m) :=
  arrayMass (fun i => fairSide t (Y i)) w

def sidePoint (t : ℝ) (Y : Fin m → Mesh N) : Euc m :=
  WithLp.toLp 2 fun i => sideMean t (Y i)

def fairValid (Y V : Fin m → Mesh N) : Prop := ∀ i, fairAllows (Y i) (V i)

theorem side_nonneg (ht : 0 ≤ t) (Y : Fin m → Mesh N) (w : Word m) : 0 ≤ sideLaw t Y w :=
  array_nonneg (fun i => fair_side_nonneg ht (Y i)) w

theorem side_total (hN : 0 < N) (ht : 0 ≤ t) (Y : Fin m → Mesh N) :
    ∑ w, sideLaw t Y w = 1 := by
  unfold sideLaw arrayMass
  rw [← Fintype.prod_sum (fun i => fairSide t (Y i))]
  exact Finset.prod_eq_one fun i _ => fair_side_one hN ht (Y i)

theorem side_marginal (hN : 0 < N) (ht : 0 ≤ t) (Y : Fin m → Mesh N) (i : Fin m) :
    (∑ w, sideLaw t Y w * signedVertex w i) = sidePoint t Y i :=
  array_marginal (P := fun j => fairSide t (Y j))
    (fun j => fair_side_one hN ht (Y j)) i meshSign

theorem fair_mass_nonneg (ht : 0 ≤ t) (Y V : Fin m → Mesh N) : 0 ≤ fairMass t Y V :=
  array_nonneg (fun i => fair_tilt_nonneg ht (Y i)) V

theorem fair_valid (ht : 0 ≤ t) (hv : 0 < fairMass t Y V) : fairValid Y V := by
  intro i
  apply fair_allows
  apply lt_of_le_of_ne (fair_tilt_nonneg ht _ _)
  exact fun he => hv.ne' (Finset.prod_eq_zero (Finset.mem_univ i) he.symm)

theorem fair_product (hN : 0 < N) (ht : 0 ≤ t) (Y V : Fin m → Mesh N) :
    tiltZ t ^ m * fairMass t Y V ≤ Real.exp (-t * (meshCost Y V - m/N)) * baseMass t V := by
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => mul_nonneg (mesh_pos ht).le (fair_tilt_nonneg ht (Y i) (V i)))
    (fun i _ => fair_tilt_upper hN ht (Y i) (V i))
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← Real.exp_sum,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_div_assoc,mul_one] at h
  exact h

end NearCube
