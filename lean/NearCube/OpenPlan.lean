-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenGraph
public import NearCube.OpenMatching

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)}
  {x z : Euc m} {v u : Word m} {i j : Fin m} {A : Finset (Word m)}

structure OpenPlan (m : ℕ) where
  first : Fin m
  second : Fin m
  weights : Coords m

def OpenPlan.special (b : OpenPlan m) (v : Word m) : Word m := flipAt v b.first

def OpenPlan.opposite (b : OpenPlan m) (v : Word m) : Word m :=
  flipAt (b.special v) b.second

def OpenPlan.valid (b : OpenPlan m) (p q : Fin m) (F : Set (Euc m))
    (v : Word m) (ρ δ : ℝ) : Prop :=
  ((b.first = p ∧ b.second = q) ∨ (b.first = q ∧ b.second = p)) ∧
  (∀ k, 0 < b.weights k) ∧
  1 ≤ b.weights b.first ∧ 1 ≤ b.weights b.second ∧
  (∀ k, k ≠ b.first → k ≠ b.second → b.weights k ≤ ρ) ∧
  (∀ z ∈ F, edgePoint v b.first z →
    Illuminates F (inwardAt (b.special v) b.weights) z) ∧
  ∀ z ∈ F, (∀ k, k ≠ b.second → edgeGap (b.opposite v) z k ≤ δ) →
    Illuminates F (inwardAt (b.special v) b.weights) z

def activeStar (A : Finset (Word m)) (F : Set (Euc m)) (v : Word m) : Prop :=
  starCenter A v ∧ cubeCorner v ∉ F

def chosenLeaf (A : Finset (Word m)) (F : Set (Euc m)) (P : Word m → OpenPlan m)
    (u : Word m) : Prop :=
  ∃ v, activeStar A F v ∧ (P v).special v = u

def planWeights (A : Finset (Word m)) (F : Set (Euc m)) (P : Word m → OpenPlan m)
    (π : Word m → Fin m) (δ : ℝ) (u : Word m) : Coords m :=
  if h : chosenLeaf A F P u then (P h.choose).weights else fun k => if k = π u then 1 else δ

def goodArrows (A : Finset (Word m)) (F : Set (Euc m)) (P : Word m → OpenPlan m)
    (π : Word m → Fin m) : Prop :=
  (∀ v ∉ A, flipAt v (π v) ∉ A) ∧
  (∀ v, activeStar A F v → π v = (P v).first) ∧
  ∀ v ∉ A, π (flipAt v (π v)) = π v →
    starCenter A v ∨ starCenter A (flipAt v (π v))

theorem chosen_unique {P : Word m → OpenPlan m}
    (hv : activeStar A F v) (hu : activeStar A F u)
    (he : (P v).special v = (P u).special u) : v = u := by
  have hv' : leafAt A ((P v).special v) (P v).first := hv.1.2 _
  have hu' : leafAt A ((P u).special u) (P u).first := hu.1.2 _
  rw [he] at hv'
  have hj : (P v).first = (P u).first := by
    by_contra h
    exact hv'.2.1 (hu'.2.2 _ h)
  unfold OpenPlan.special at he
  rw [hj] at he
  simpa only [flip_twice] using congrArg (fun w => flipAt w (P u).first) he

theorem plan_special {P : Word m → OpenPlan m} {π : Word m → Fin m} {δ : ℝ}
    (hv : activeStar A F v) :
    planWeights A F P π δ ((P v).special v) = (P v).weights := by
  have h : chosenLeaf A F P ((P v).special v) := ⟨v,hv,rfl⟩
  rw [planWeights,dif_pos h,chosen_unique (P := P) h.choose_spec.1 hv h.choose_spec.2]

end NearCube
