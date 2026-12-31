-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateMass
public import NearCube.RateTargets
public import NearCube.TiltRate

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

theorem list_mass (hm : 0 < m) (ha : 0 < a) (ht : 0 ≤ t) (hD : truncLists m a D) :
    Real.exp (-t*(a*m+3)) ≤ (D.card:ℝ) * (2*m) * tiltZ t ^ m := by
  have hd (x : ↥D) : x.val ≠ 0 := fun he => hD.1 (he ▸ x.property)
  choose Y hY using fun x => direction_targets hm ha (hd x)
  have hh (V : Fin m → Mesh m) : ∃ r : ↥D × Fin (2*m),
      meshValid (Y r.1 r.2) V ∧ meshCost (Y r.1 r.2) V ≤ a*m+2 := by
    obtain ⟨x,hx,hi⟩ := (trunc_lists_iff hm ha hD.1).mp hD _ (cell_point_cube hm V)
    obtain ⟨j,hj⟩ := hY ⟨x,hx⟩ V hi
    exact ⟨(⟨x,hx⟩,j),hj⟩
  simpa using cover_mass hm ht (fun r : ↥D × Fin (2*m) => Y r.1 r.2) hh

/-- The lower bound in Theorem 12.1(a), for every admissible list. -/
theorem rate_lower (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m → ∀ D : Finset (Euc m),
      truncLists m a D → c * rate a ^ m / m ≤ D.card := by
  obtain ⟨⟨t,ht,he⟩,_⟩ := rate_max ha
  refine ⟨Real.exp (-3*t) / 2,by positivity,?_⟩
  intro m hm D hD
  have hl := list_mass hm ha ht hD
  rw [show -t*(a*m+3) = -3*t + m*(-t*a) by ring,Real.exp_add,Real.exp_nat_mul] at hl
  have hp := mesh_pos ht
  rw [← he,div_pow,div_le_iff₀ (by positivity)]
  field_simp
  rw [neg_mul,neg_mul] at hl
  linarith only [hl]

end NearCube
