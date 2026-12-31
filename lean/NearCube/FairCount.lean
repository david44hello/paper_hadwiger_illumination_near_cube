-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FairScale
public import NearCube.FairTarget
public import NearCube.FairGrowth
public import NearCube.FairTail

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

variable {w u : Word m} {S : Finset (Word m)} {h c β : ℝ}

theorem fair_count (hm : 0 < m) (hN : 0 < N) (hh : 0 < h) (hu : h ≤ 1)
    (hw : fairWindow a h L t Y) (hmesh : (1:ℝ)/N ≤ h) (S : Finset (Word m)) :
    sideEvent t Y S ≤ 2 * Real.exp (-(m*(h/2)^2)) +
      windowLoss h L m * ∑ w ∈ S, sideSuccess a L Y w := by
  have ht := hh.le.trans hw.1.1
  have hl := window_loss_nonneg h (hh.trans_le (hw.1.1.trans hw.1.2)) m
  rw [side_split,side_success_sum]
  refine le_trans ?_ (add_le_add_left (fair_concentration hN ht hh hu Y) _)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun V _ => ?_
  have hn : 0 ≤ windowLoss h L m * (2^m *
      (if meshWord V ∈ S ∧ fairHit a Y V then sampleLaw L V else 0)) := by
    split <;> first | positivity | exact mul_nonneg hl (mul_nonneg (by positivity) (sample_nonneg _ _))
  have hp := fair_mass_nonneg ht Y V
  split
  · rename_i hv
    split
    · exact le_add_of_nonneg_right hn
    rename_i hc
    rw [zero_add]
    rcases hp.eq_or_lt with he|he
    · exact he.ge.trans hn
    have hd := le_of_not_gt hc
    have hgood : fairHit a Y V := ⟨fair_valid ht he,by linarith [hw.2.1,(abs_le.mp hd).2]⟩
    rw [ite_eq_left (And.intro hv hgood)]
    exact fair_untilt hm hN hh hw hmesh hd
  exact add_nonneg (by split <;> linarith) hn

theorem fair_abundance (hh : 0 < h) (hu : h ≤ 1) (hL : h ≤ L) (hβ : 0 < β)
    (a : ℝ) : ∀ᶠ m : ℕ in atTop, ∀ (Y : Fin m → Mesh (4*m)) (t : ℝ),
      fairWindow a h L t Y → ∀ S : Finset (Word m), β ≤ sideEvent t Y S →
      500*(m:ℝ)^6 ≤ ∑ w ∈ S, sideSuccess a L Y w := by
  have hp := hh.trans_le hL
  filter_upwards [fair_decay hh hβ,window_growth hh hp hβ,eventually_gt_atTop (0:ℕ),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/h))]
    with m hd hg hm hn
  intro Y t hw S hs
  have hmesh : (1:ℝ)/↑(4*m) ≤ h := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hh] at hn
    push_cast
    nlinarith
  by_contra! hf
  have h1 := fair_count hm (by omega) hh hu hw hmesh S
  linarith [mul_le_mul_of_nonneg_left hf.le (window_loss_nonneg h hp m)]

end NearCube
