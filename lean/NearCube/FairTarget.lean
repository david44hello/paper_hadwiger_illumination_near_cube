-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FairSplit

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

variable {w u : Word m} {S : Finset (Word m)} {h c β : ℝ}

def fairHit (a : ℝ) (Y V : Fin m → Mesh N) : Prop :=
  fairValid Y V ∧ meshCost Y V ≤ a*m

def sideHit (a : ℝ) (Y : Fin m → Mesh N) (w : Word m) (A : Levels m N) : Prop :=
  fairHit a Y (combineMesh w A)

def sideSuccess (a L : ℝ) (Y : Fin m → Mesh N) (w : Word m) :=
  ∑ A, if sideHit a Y w A then levelLaw L w A else 0

theorem side_success_mem (hN : 0 < N) (a L : ℝ) (Y : Fin m → Mesh N) (w : Word m) :
    sideSuccess a L Y w ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun A _ => by split; exact level_nonneg _ _ _;exact le_rfl
  refine le_trans ?_ (level_total hN L w).le
  exact Finset.sum_le_sum fun A _ => by split; exact le_rfl; exact level_nonneg _ _ _

theorem side_success_sum (a L : ℝ) (Y : Fin m → Mesh N) (S : Finset (Word m)) :
    (∑ w ∈ S, sideSuccess a L Y w) =
      2^m * ∑ V, if meshWord V ∈ S ∧ fairHit a Y V then sampleLaw L V else 0 := by
  rw [mesh_split,Finset.mul_sum,
    show S = Finset.univ.filter (fun w => w ∈ S) by ext; simp,Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  have he (A : Levels m N) : meshWord (combineMesh w A) = w := rfl
  by_cases hw : w ∈ S
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and,he,hw,ite_true,sideSuccess,
      levelLaw,Finset.mul_sum,mul_ite,mul_zero]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases he' : sideHit a Y w A
    · rw [ite_eq_left he',ite_eq_left (show fairHit a Y (combineMesh w A) from he')]
    rw [ite_eq_right he',ite_eq_right (show ¬fairHit a Y (combineMesh w A) from he')]
  simp [he,hw]

end NearCube
