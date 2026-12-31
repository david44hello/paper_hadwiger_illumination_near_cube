-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GapExists
public import NearCube.GapList
public import NearCube.RobustCore

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

variable {g : GapData α} {χ : Word n → Bool} {P : Word n → GridCenters m}
  {b : Word n} {U : Set (Euc m)}

/-- One list per corner of the base. -/
structure GapFamily (g : GapData α) (K : Set (Euc n × Euc m)) (T : ℝ)
    (χ : Word n → Bool) (P : Word n → GridCenters m) : Prop where
  ready : GapReady g m
  tpos : 0 < T
  tsmall : T ≤ g.ε/4
  convex : Convex ℝ K
  core : unitCube n ×ˢ scaledCore m α (T/20) ⊆ K
  chosen : ∀ b, chosenCenters g.a g.h g.L g.β (gapMissing K T χ b) (P b)

variable (f : GapFamily g K T χ P)

include f

theorem GapFamily.dim : 0 < m := by have := f.ready.size;omega

theorem GapFamily.delta : T/20 ≤ g.r^2/4 := by linarith [g.radius,f.tsmall,g.epos]

theorem GapFamily.tiny : T/20 ≤ 0.001 := by linarith [f.tsmall,g.esmall]

theorem GapFamily.slice (hp : p ∈ unitCube n) : scaledCore m α (T/20) ⊆ sliceAt K p :=
  fun _ h => f.core ⟨hp,h⟩

theorem GapFamily.zero (hp : p ∈ unitCube n) : (0:Euc m) ∈ sliceAt K p := by
  apply f.slice hp
  refine ⟨0,⟨fun i => by simp,?_⟩,smul_zero _⟩
  simp
  exact mul_nonneg (by linarith [g.alphaLower]) (by positivity)

theorem GapFamily.slice_convex (p : Euc n) : Convex ℝ (sliceAt K p) := by
  intro x hx y hy a b ha hb hab
  have h := f.convex (show (p,x) ∈ K from hx) (show (p,y) ∈ K from hy) ha hb hab
  change (a • p + b • p, a • x + b • y) ∈ K at h
  rw [← add_smul,hab,one_smul] at h
  exact h

end NearCube
