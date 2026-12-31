-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateCross
public import NearCube.RateCdf

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {T : ℝ}

def meshHits (Y V : Fin m → Mesh N) (T : ℝ) : Prop :=
  meshValid Y V ∧ meshCost Y V ≤ T

theorem strip_mass (hN : 0 < N) (ht : 0 ≤ t) (he : meshBelow t Y T = 1/2) :
    1/4 ≤ (m:ℝ) * ∑ V, if T-1 < meshCost Y V ∧ meshCost Y V ≤ T then tiltMass t Y V else 0 := by
  let P := fun i => meshTilt t (Y i)
  let E := fun i => cellError (Y i)
  have hc := crossing_mass (P := P) (e := E) (T := T)
    (fun i v => mesh_tilt_nonneg ht _ _) (tilt_mass_total hN ht Y)
    (fun i v hv => ⟨abs_nonneg _,mesh_error_le hN (tilt_allows hv)⟩) he
  apply hc.trans_eq
  congr 1
  refine Finset.sum_congr rfl fun V _ => ?_
  by_cases h : T-1 < meshCost Y V ∧ meshCost Y V ≤ T
  · rw [ite_eq_left (show inStrip E T V from h),ite_eq_left h]
    rfl
  rw [ite_eq_right (show ¬inStrip E T V from h),ite_eq_right h]

theorem strip_untilt (hN : 0 < N) (ht : 0 ≤ t) (he : meshBelow t Y T = 1/2) :
    tiltZ t ^ m ≤ 4*m*Real.exp (-t * (T-1-m/N)) *
      ∑ V, if meshHits Y V T then baseMass t V else 0 := by
  have hz := mesh_pos ht
  have h (V) :
      tiltZ t ^ m * (if T-1 < meshCost Y V ∧ meshCost Y V ≤ T then tiltMass t Y V else 0) ≤
      Real.exp (-t * (T-1-m/N)) * (if meshHits Y V T then baseMass t V else 0) := by
    have hb := base_mass_nonneg ht V
    split_ifs with hs hh
    · apply (product_upper hN ht Y V).trans
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (sub_le_sub_right hs.1.le _) (neg_nonpos.mpr ht))) hb
    · have hn : tiltMass t Y V = 0 := le_antisymm (le_of_not_gt fun hp =>
        hh ⟨tilt_valid ht hp,hs.2⟩) (tilt_mass_nonneg ht _ _)
      simp [hn]
    · rw [mul_zero]; positivity
    simp
  have hl := Finset.sum_le_sum (s := Finset.univ) fun V _ => h V
  rw [← Finset.mul_sum,← Finset.mul_sum] at hl
  have hr := mul_le_mul_of_nonneg_left (strip_mass hN ht he) (pow_pos hz m).le
  linarith only [hr,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) m)]

end NearCube
