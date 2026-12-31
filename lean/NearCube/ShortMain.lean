-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortWindow
public import NearCube.ShortFinite
public import NearCube.FaceBound

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {ρ r₀ : ℝ}

theorem shortening_window (hρ : ρ ∈ Set.Ioo (5/2) (13/5)) (hz : shortThreshold ρ = 0)
    (hr : ρ < r₀) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ k ≥ N, ∀ m : ℕ, r₀ * (k:ℝ) ≤ m → m ≤ 3*k →
      ∃ s, shorteningCondition m k s := by
  by_contra! h
  have hex (i : ℕ) : ∃ k ≥ i+1, ∃ m : ℕ, r₀ * (k:ℝ) ≤ m ∧ m ≤ 3*k ∧
      ∀ s, ¬ shorteningCondition m k s := h (i+1) (by omega)
  choose k hk m hm hm' hbad using hex
  have ht : Tendsto k atTop atTop :=
    tendsto_atTop_mono (f := fun i : ℕ => i) (fun i => by have := hk i; omega) tendsto_id
  have hmem (i : ℕ) : (m i:ℝ)/k i ∈ Icc r₀ 3 := by
    have hk' : 0 < k i := by have := hk i; omega
    have hp : (0:ℝ) < k i := by positivity
    exact ⟨(le_div_iff₀ hp).mpr (hm i),(div_le_iff₀ hp).mpr (by exact_mod_cast hm' i)⟩
  obtain ⟨r,hr',f,hf,hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have ht' := ht.comp hf.tendsto_atTop
  have hl := hρ.1.trans (hr.trans_le hr'.1)
  have hh := threshold_strict (show ρ ∈ Icc (5/2) 3 from ⟨hρ.1.le,hρ.2.le.trans (by norm_num)⟩)
    ⟨hl.le,hr'.2⟩ (hr.trans_le hr'.1)
  rw [hz] at hh
  obtain ⟨b,hb,hb',hp⟩ := exponent_margin hl hh
  exact limit_window ht' (show atScale (k ∘ f) (m ∘ f) r from hlim)
    (scale_floor ht' (by linarith : 0 < b)) hb hb' hp fun i => hbad (f i) _

/-- Theorem 17.3(b). Strict increase and uniqueness are in threshold_strict and threshold_root. -/
theorem below_asymptotic (hρ : ρ ∈ Set.Ioo (5/2) (13/5)) (hz : shortThreshold ρ = 0)
    (hr : ρ < r₀) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ m : ℕ, r₀ * (k:ℝ) ≤ m → belowConclusion m k := by
  obtain ⟨N,hN,h⟩ := shortening_window hρ hz hr
  refine ⟨N,?_⟩
  intro k hk m hm
  have hk' := hN.trans hk
  rcases le_or_gt m (3*k) with hi | hi
  · obtain ⟨s,hs⟩ := h k hk m hm hi
    exact below_finite hk' hs
  exact ⟨⟨_,diagonal_card m,diagonal_universal hk' hi⟩,
    fun _ hn _ _ hK => above_three hn hk' hi hK⟩

theorem below_thirteen_fifths :
    ∃ N : ℕ, ∀ k ≥ N, ∀ m : ℕ, 13/5 * (k:ℝ) ≤ m → belowConclusion m k := by
  obtain ⟨ρ,⟨hρ,hz⟩,_⟩ := threshold_root
  exact below_asymptotic hρ hz hρ.2

end NearCube
