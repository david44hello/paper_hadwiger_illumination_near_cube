-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FairGap
public import NearCube.FairLarge

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

variable {w u : Word m} {S : Finset (Word m)} {h c β : ℝ}

/-- There is room below the target cost, and a uniform gain over the trivial rate. -/
def fairWindow (a h L t : ℝ) (Y : Fin m → Mesh N) : Prop :=
  t ∈ Icc h L ∧ totalMean t Y + h*m ≤ a*m ∧
  ∃ u : ℝ, (t ≤ u ∨ alphaStar ≤ u) ∧ (u+3*h)*m ≤ totalMean t Y

def richGrid (r : ℝ) (Y : Fin m → Mesh N) : Prop := r/50*m ≤ signCost Y

theorem choose_window (ha : alphaStar < a) (hr : 0 < r) :
    ∃ h L : ℝ, 0 < h ∧ h ≤ 1 ∧ h ≤ L ∧
    ∀ {m N : ℕ}, 0 < N → (1:ℝ)/N ≤ h → ∀ Y : Fin m → Mesh N,
      richGrid r Y → ∃ t, fairWindow a h L t Y := by
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have hp : 1/5 < b := by linarith [alpha_star_bounds.1]
  obtain ⟨L,hL,he⟩ := large_mean_parameter hp
  obtain ⟨h,hh,hh'⟩ := exists_between (show 0 < min (min (min 1 L) (r/300))
      (min (min (b/4) (a-b)) ((b-alphaStar)/3)) by
    have : 0 < b := by linarith
    have : 0 < a-b := sub_pos.mpr hba
    have : 0 < b-alphaStar := sub_pos.mpr hb
    positivity)
  simp only [lt_min_iff] at hh'
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,⟨h4,h5⟩,h6⟩ := hh'
  refine ⟨h,L,hh,h1.le,h2.le,?_⟩
  intro m N hN hmesh Y hY
  obtain ⟨t,ht,hu,hcases⟩ := fair_choose hN hh h2.le (by linarith : 0 < b)
    (hmesh.trans h4.le) he Y
  refine ⟨t,ht,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right h5.le (Nat.cast_nonneg (α := ℝ) m)]
  rcases hcases with h0|h0
  · subst t
    refine ⟨h,Or.inl le_rfl,?_⟩
    unfold richGrid at hY
    linarith [total_mean_lower hN hh.le Y,
      mul_le_mul_of_nonneg_right h3.le (Nat.cast_nonneg (α := ℝ) m)]
  exact ⟨alphaStar,Or.inr le_rfl,by rw [h0];gcongr;linarith⟩

end NearCube
