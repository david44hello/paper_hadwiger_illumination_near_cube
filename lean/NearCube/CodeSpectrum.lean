-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S U R T A : Finset (Word m)} {v w : Word m} {i j : Fin m} {c : Bool}

def cubeChar (s v : Word m) : ℝ := ∏ i, if s i then diagonal v i else 1

def cubeCoeff (f : Word m → ℝ) (s : Word m) : ℝ := ∑ v, f v * cubeChar s v

def cubeAdj (f : Word m → ℝ) (v : Word m) : ℝ := ∑ i, f (flipAt v i)

def cubeEig (s : Word m) : ℝ := ∑ i, diagonal s i

def cubeInd (U : Finset (Word m)) (v : Word m) : ℝ := if v ∈ U then 1 else 0

theorem cube_char_comm (v w : Word m) : cubeChar v w = cubeChar w v := by
  refine Finset.prod_congr rfl fun i _ => ?_
  cases h : v i <;> cases h' : w i <;> simp [diagonal,signedVertex,h,h']

theorem cube_char_sq (v w : Word m) : cubeChar v w * cubeChar v w = 1 := by
  rw [cubeChar,← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rcases diagonal_entry w i with h|h <;> cases v i <;> simp [h]

theorem cube_char_flip (v w : Word m) (i : Fin m) :
    cubeChar v (flipAt w i) = diagonal v i * cubeChar v w := by
  have he : (∏ j ∈ Finset.univ.erase i, if v j then diagonal (flipAt w i) j else 1) =
      ∏ j ∈ Finset.univ.erase i, if v j then diagonal w j else 1 := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [diagonal,signedVertex,flipAt,(Finset.mem_erase.mp hj).1]
  unfold cubeChar
  rw [← Finset.mul_prod_erase _ (fun j => if v j then diagonal (flipAt w i) j else 1)
       (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => if v j then diagonal w j else 1)
       (Finset.mem_univ i),he,← mul_assoc]
  congr 1
  cases hv : v i <;> cases hw : w i <;> simp [diagonal,signedVertex,flipAt,hv,hw]

theorem cube_orthogonal (v w : Word m) :
    (∑ s, cubeChar s v * cubeChar s w) = if v = w then (2:ℝ)^m else 0 := by
  by_cases h : v = w
  · subst w
    simp [cube_char_sq,Word]
  rw [if_neg h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have he (s : Word m) : cubeChar (flipAt s i) v * cubeChar (flipAt s i) w =
      -(cubeChar s v * cubeChar s w) := by
    rw [cube_char_comm _ v,cube_char_comm _ w,cube_char_flip,cube_char_flip,
      cube_char_comm v s,cube_char_comm w s]
    have hd : diagonal v i * diagonal w i = -1 := by
      cases hv : v i <;> cases hw : w i <;> simp [diagonal,signedVertex,hv,hw] at hi ⊢
    linear_combination cubeChar s v * cubeChar s w * hd
  have hs : (∑ s, cubeChar (flipAt s i) v * cubeChar (flipAt s i) w) =
      ∑ s, cubeChar s v * cubeChar s w :=
    Equiv.sum_comp (bitFlip i) (fun s => cubeChar s v * cubeChar s w)
  simp_rw [he,Finset.sum_neg_distrib] at hs
  linarith

theorem cube_parseval (f : Word m → ℝ) :
    (∑ s, cubeCoeff f s ^ 2) = (2:ℝ)^m * ∑ v, f v ^ 2 := by
  have he (s) : cubeCoeff f s ^ 2 =
      ∑ v, ∑ w, f v * f w * (cubeChar s v * cubeChar s w) := by
    rw [sq,cubeCoeff,Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,cube_orthogonal]
  simp [mul_ite]
  ring

theorem cube_eigen (f : Word m → ℝ) (s : Word m) :
    cubeCoeff (cubeAdj f) s = cubeEig s * cubeCoeff f s := by
  unfold cubeCoeff cubeAdj cubeEig
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,← Equiv.sum_comp (bitFlip i)
    (fun v => f (flipAt v i) * cubeChar s v)]
  refine Finset.sum_congr rfl fun v _ => ?_
  change f (flipAt (flipAt v i) i) * cubeChar s (flipAt v i) = _
  rw [flip_twice,cube_char_flip]
  ring

end NearCube
