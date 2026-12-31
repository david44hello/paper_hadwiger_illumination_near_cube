-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FairArray
public import NearCube.SamplerLaw

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

variable {w u : Word m} {S : Finset (Word m)} {h c β : ℝ}

abbrev Levels (m N : ℕ) := Fin m → Fin (N+1)

def combineMesh (w : Word m) (A : Levels m N) : Fin m → Mesh N := fun i => (w i,A i)

def meshPair : Word m × Levels m N ≃ (Fin m → Mesh N) where
  toFun p := combineMesh p.1 p.2
  invFun V := (meshWord V,fun i => (V i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem mesh_split (f : (Fin m → Mesh N) → ℝ) :
    (∑ V, f V) = ∑ w, ∑ A, f (combineMesh w A) := by
  rw [← Equiv.sum_comp meshPair f,Fintype.sum_prod_type]
  rfl

def sideEvent (t : ℝ) (Y : Fin m → Mesh N) (S : Finset (Word m)) :=
  ∑ w, if w ∈ S then sideLaw t Y w else 0

theorem side_split (t : ℝ) (Y : Fin m → Mesh N) (S : Finset (Word m)) :
    sideEvent t Y S = ∑ V, if meshWord V ∈ S then fairMass t Y V else 0 := by
  rw [sideEvent,mesh_split]
  refine Finset.sum_congr rfl fun w _ => ?_
  have he (A : Levels m N) : meshWord (combineMesh w A) = w := rfl
  simp only [he]
  split
  · exact Fintype.prod_sum (fun i j => fairTilt t (Y i) (w i,j))
  simp

def levelLaw (L : ℝ) (w : Word m) (A : Levels m N) :=
  (2:ℝ)^m * sampleLaw L (combineMesh w A)

theorem level_nonneg (L : ℝ) (w : Word m) (A : Levels m N) :
    0 ≤ levelLaw L w A := mul_nonneg (by positivity) (sample_nonneg _ _)

theorem level_total (hN : 0 < N) (L : ℝ) (w : Word m) :
    (∑ A : Levels m N, levelLaw L w A) = 1 := by
  have he (u : Word m) (A : Levels m N) :
      sampleLaw L (combineMesh u A) = sampleLaw L (combineMesh w A) := rfl
  have ht := sample_total hN L m
  rw [mesh_split] at ht
  simp only [he,Finset.sum_const,Finset.card_univ,Word,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at ht
  rw [show (∑ A : Levels m N, levelLaw L w A) =
    2^m * ∑ A : Levels m N, sampleLaw L (combineMesh w A) by rw [Finset.mul_sum];rfl]
  exact ht

end NearCube
