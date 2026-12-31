-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private lemma tiltDen_one_le {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ 2 - Real.exp (-t) := by
  have h : Real.exp (-t) ≤ Real.exp 0 :=
    Real.exp_le_exp.mpr (neg_nonpos.mpr ht)
  rw [Real.exp_zero] at h
  linarith

private lemma tiltDen_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < 2 - Real.exp (-t) :=
  lt_of_lt_of_le zero_lt_one (tiltDen_one_le ht)

private lemma tiltZ_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < tiltZ t := by
  unfold tiltZ
  exact div_pos (tiltDen_pos ht) (by positivity)

private lemma tiltFrac_le {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) / (2 - Real.exp (-t)) ≤ 1 + t := by
  apply (div_le_iff₀ (tiltDen_pos ht)).2
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (tiltDen_one_le ht)
      (show 0 ≤ 1 + t by positivity)

private lemma tiltRatio_le_two_iff {α t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t * α) / tiltZ t ≤ 2 ↔
      (1 + t) / (2 - Real.exp (-t)) ≤ Real.exp (t * α) := by
  have hp : 0 < 2 * (1 + t) := by positivity
  rw [div_le_iff₀ (tiltZ_pos ht), neg_mul, Real.exp_neg, ← one_div,
    tiltZ, ← mul_div_assoc, div_le_div_iff₀ (Real.exp_pos (t * α)) hp,
    div_le_iff₀ (tiltDen_pos ht)]
  constructor <;> intro h <;> nlinarith only [h]

private lemma tiltLog_le_iff {α t : ℝ} (ht : 0 < t) :
    Real.log ((1 + t) / (2 - Real.exp (-t))) / t ≤ α ↔
      (1 + t) / (2 - Real.exp (-t)) ≤ Real.exp (t * α) := by
  have hp : 0 < (1 + t) / (2 - Real.exp (-t)) :=
    div_pos (by positivity) (tiltDen_pos ht.le)
  rw [div_le_iff₀ ht, Real.log_le_iff_le_exp hp, mul_comm α t]

private lemma tiltLog_le_one {t : ℝ} (ht : 0 < t) :
    Real.log ((1 + t) / (2 - Real.exp (-t))) / t ≤ 1 := by
  apply (tiltLog_le_iff ht).2
  rw [mul_one]
  refine (tiltFrac_le ht.le).trans ?_
  simpa only [add_comm] using Real.add_one_le_exp t

private lemma alphaStar_le_iff (α : ℝ) :
    alphaStar ≤ α ↔
      ∀ t : ℝ, 0 ≤ t → Real.exp (-t * α) / tiltZ t ≤ 2 := by
  let L : Set.Ioi (0 : ℝ) → ℝ := fun t =>
    Real.log ((1 + t.val) / (2 - Real.exp (-t.val))) / t.val
  letI : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  have hb : BddAbove (Set.range L) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact tiltLog_le_one t.property
  change (⨆ t : Set.Ioi (0 : ℝ), L t) ≤ α ↔ _
  constructor
  · intro h t ht
    rcases ht.eq_or_lt with he | ht'
    · subst t
      norm_num [tiltZ, Real.exp_zero]
    · have hL : L ⟨t, ht'⟩ ≤ α :=
        (le_ciSup hb (⟨t, ht'⟩ : Set.Ioi (0 : ℝ))).trans h
      exact (tiltRatio_le_two_iff ht).2 ((tiltLog_le_iff ht').1 hL)
  · intro h
    refine ciSup_le ?_
    intro t
    have ht : 0 < t.val := t.property
    exact (tiltLog_le_iff ht).2
      ((tiltRatio_le_two_iff ht.le).1 (h t.val ht.le))

private lemma tilt_tail {α : ℝ} (ha : 0 < α) :
    ∃ b : ℝ, 0 ≤ b ∧
      ∀ t : ℝ, b ≤ t → Real.exp (-t * α) / tiltZ t ≤ 2 := by
  refine ⟨4 / α ^ 2, by positivity, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t :=
    le_trans (show (0 : ℝ) ≤ 4 / α ^ 2 by positivity) ht
  have ht1 : 4 ≤ t * α ^ 2 :=
    (div_le_iff₀ (show 0 < α ^ 2 by positivity)).1 ht
  have hsq : t ≤ (t * α / 2) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht1 ht0]
  have hx : 0 ≤ t * α / 2 := by positivity
  apply (tiltRatio_le_two_iff ht0).2
  calc
    (1 + t) / (2 - Real.exp (-t)) ≤ 1 + t := tiltFrac_le ht0
    _ ≤ (t * α / 2 + 1) ^ 2 := by
      nlinarith only [hsq, hx]
    _ ≤ (Real.exp (t * α / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2
    _ = Real.exp (t * α) := by
      rw [sq, ← Real.exp_add, add_halves]

private lemma tilt_continuousOn (α b : ℝ) :
    ContinuousOn (fun t : ℝ => Real.exp (-t * α) / tiltZ t)
      (Set.Icc 0 b) := by
  have hn : Continuous (fun t : ℝ => 2 - Real.exp (-t)) := by
    fun_prop
  have hd : Continuous (fun t : ℝ => 2 * (1 + t)) := by
    fun_prop
  have hz : ContinuousOn tiltZ (Set.Icc 0 b) := by
    unfold tiltZ
    refine hn.continuousOn.div hd.continuousOn ?_
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    change 2 * (1 + t) ≠ 0
    positivity
  have he : Continuous (fun t : ℝ => Real.exp (-t * α)) := by
    fun_prop
  exact he.continuousOn.div hz (fun t ht => (tiltZ_pos ht.1).ne')

theorem rate_max {α : ℝ} (ha : 0 < α) :
    (∃ t : ℝ, 0 ≤ t ∧ Real.exp (-t*α) / tiltZ t = rate α) ∧
    2 ≤ rate α ∧ (rate α = 2 ↔ alphaStar ≤ α) := by
  let f : ℝ → ℝ := fun t => Real.exp (-t * α) / tiltZ t
  have hzero : f 0 = 2 := by
    norm_num [f, tiltZ, Real.exp_zero]
  obtain ⟨b, hb, htail⟩ := tilt_tail ha
  have h0 : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb⟩
  have hc : ContinuousOn f (Set.Icc 0 b) := tilt_continuousOn α b
  obtain ⟨u, hu, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ hc
  have htwo : 2 ≤ f u := by
    calc
      2 = f 0 := hzero.symm
      _ ≤ f u := hmax h0
  have hub : ∀ t : ℝ, 0 ≤ t → f t ≤ f u := by
    intro t ht
    rcases le_total t b with h | h
    · exact hmax (show t ∈ Set.Icc 0 b from ⟨ht, h⟩)
    · exact (htail t h).trans htwo
  let F : Set.Ici (0 : ℝ) → ℝ := fun t => f t.val
  letI : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  have hbound : BddAbove (Set.range F) := by
    refine ⟨f u, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hub t.val t.property
  have heq : f u = rate α := by
    change f u = ⨆ t : Set.Ici (0 : ℝ), F t
    apply le_antisymm
    · exact le_ciSup hbound (⟨u, hu.1⟩ : Set.Ici (0 : ℝ))
    · refine ciSup_le ?_
      intro t
      exact hub t.val t.property
  refine ⟨⟨u, hu.1, heq⟩, htwo.trans heq.le, ?_⟩
  rw [← heq, alphaStar_le_iff]
  constructor
  · intro h t ht
    exact (hub t ht).trans h.le
  · intro h
    exact le_antisymm (h u hu.1) htwo

end NearCube
