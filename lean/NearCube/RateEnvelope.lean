-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshData
public import NearCube.TiltRate
public import NearCube.TiltThreshold

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {R : ℝ}

/-- A bound needed only away from the region already served by signs. -/
def rateEnvelope (a b R : ℝ) : Prop :=
  0 < b ∧ b ≤ a ∧ 1 ≤ R ∧ ∀ t : ℝ, 0 ≤ t → a-b ≤ 4*t →
    Real.exp (-t*b) ≤ R * tiltZ t

theorem rate_majorant (ha : 0 < a) (ht : 0 ≤ t) :
    Real.exp (-t*a) ≤ rate a * tiltZ t := by
  let f : Ici (0:ℝ) → ℝ := fun u => Real.exp (-u.val*a) / tiltZ u.val
  have hh : BddAbove (range f) := by
    by_contra h
    have hl := (rate_max ha).2.1
    change 2 ≤ sSup (range f) at hl
    rw [csSup_of_not_bddAbove h,Real.sSup_empty] at hl
    norm_num at hl
  exact (div_le_iff₀ (mesh_pos ht)).mp (le_ciSup hh (⟨t,ht⟩ : Ici (0:ℝ)))

theorem rate_full (ha : 0 < a) : rateEnvelope a a (rate a) :=
  ⟨ha,le_refl _,by linarith [(rate_max ha).2.1],fun _ ht _ => rate_majorant ha ht⟩

theorem rate_strict (ha : alphaStar < a) :
    ∃ b c : ℝ, 0 < c ∧ rateEnvelope a b (2 * Real.exp (-c)) := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  have hp : 0 < alphaStar := by linarith [alpha_star_bounds.1]
  let c := min (1/2) ((a-b)*(b-alphaStar)/4)
  have hc : 0 < c := lt_min (by norm_num)
    (div_pos (mul_pos (sub_pos.mpr hb') (sub_pos.mpr hb)) (by norm_num))
  refine ⟨b,c,hc,hp.trans hb,hb'.le,?_,?_⟩
  · linarith [Real.add_one_le_exp (-c),show c ≤ 1/2 from min_le_left _ _]
  intro t ht h
  have hu := rate_majorant hp ht
  rw [(rate_max hp).2.2.mpr le_rfl] at hu
  have hd : -t*b ≤ -c + -t*alphaStar := by
    have h1 : c ≤ (a-b)*(b-alphaStar)/4 := min_le_right _ _
    linarith [mul_le_mul_of_nonneg_right h (sub_pos.mpr hb).le]
  refine (Real.exp_le_exp.mpr hd).trans ?_
  rw [Real.exp_add]
  exact (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans_eq (by ring)

end NearCube
