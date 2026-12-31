-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EqualData
public import NearCube.TrialData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ}

def edgePoint (v : Word m) (i : Fin m) (z : Euc m) : Prop :=
  z i ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ j, j ≠ i → z j = cubeCorner v j

def prefers (a : Coords m) (v : Word m) : Prop :=
  ∀ i, a i * trialSign v i = -|a i|

def below (F : Set (Euc m)) (z : Euc m) (a : Coords m) : Prop :=
  ∀ y ∈ F, form a y ≤ form a z

def hasPreference (F : Set (Euc m)) (z : Euc m) (v : Word m) : Prop :=
  ∃ a : Coords m, below F z a ∧ 0 < loss a z ∧ prefers a v

def servesAt (F : Set (Euc m)) (z d : Euc m) : Prop :=
  ∀ a : Coords m, a ≠ 0 → below F z a → form a d < 0

def leafAt (A : Finset (Word m)) (v : Word m) (i : Fin m) : Prop :=
  v ∉ A ∧ flipAt v i ∉ A ∧ ∀ j, j ≠ i → flipAt v j ∈ A

def starCenter (A : Finset (Word m)) (v : Word m) : Prop :=
  v ∉ A ∧ ∀ i, leafAt A (flipAt v i) i

def edgesIn (A : Finset (Word m)) (v : Word m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => flipAt v i ∉ A)

def liveVertex (A : Finset (Word m)) (v : Word m) : Prop :=
  v ∉ A ∧ 2 ≤ (edgesIn A v).card ∧ ¬ starCenter A v

theorem edge_point_flip {i : Fin m} {v : Word m} {z : Euc m}
    (h : edgePoint v i z) : edgePoint (flipAt v i) i z := by
  refine ⟨h.1,fun j hj => ?_⟩
  rw [h.2 j hj]
  simp [cubeCorner,flipAt,hj]

theorem gap_flip {v : Word m} {z : Euc m} (hz : z ∈ unitCube m) (i : Fin m) :
    edgeGap v z i + edgeGap (flipAt v i) z i = 1 := by
  obtain ⟨h0,h1⟩ := hz i
  cases hw : v i <;> simp [edgeGap,cubeCorner,flipAt,hw,abs_of_nonneg h0,
    abs_of_nonpos (sub_nonpos.mpr h1)] <;> ring

theorem flips_commute {i j : Fin m} (v : Word m) (h : i ≠ j) :
    flipAt (flipAt v i) j = flipAt (flipAt v j) i := by
  funext k
  by_cases hi : k = i
  · subst k; simp [flipAt,h]
  by_cases hj : k = j
  · subst k; simp [flipAt,h.symm]
  simp [flipAt,hi,hj]

end NearCube
