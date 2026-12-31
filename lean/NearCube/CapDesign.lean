-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CapLowerOrder

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {p δ u : ℝ}

/-- Parameters for two levels of weights. Rounding the group size upward
allows the mean to drop below one. It will be restored by adding a constant. -/
structure CapDesign (n r : ℕ) (p δ : ℝ) where
  d : ℝ
  t : ℝ
  L : Sample n
  low : p ≤ d
  high : δ ≤ d
  small : d ≤ 1/10^8
  large : 1 ≤ t
  branch : t = r ∨ t * capLog d = capLog p
  price : d*t ≤ capScale r p δ
  lower : 100*n*d*t ≤ r*(L.card:ℝ)
  upper : (r:ℝ)*L.card ≤ 200*n*d*t

theorem design_numbers (h : CapLayer n r p δ u) (hs : capScale r p δ ≤ 1/10^8) :
    ∃ d t : ℝ, p ≤ d ∧ δ ≤ d ∧ d ≤ 1/10^8 ∧ 1 ≤ t ∧
    (t = r ∨ t * capLog d = capLog p) ∧ d*t ≤ capScale r p δ := by
  have hd : 0 < capLog δ := by linarith [cap_log_one h.hδ h.h1]
  have hp : 0 < capLog p := by linarith [cap_log_one h.hp h.compare.2.2]
  have he : capScale r p δ = p+δ*capFactor r p δ := by
    unfold capScale at *
    rw [min_eq_right]
    by_contra! ha
    rw [min_eq_left ha.le] at hs
    linarith
  rcases le_total δ p with h1 | h1
  · have hr := h.hr
    have h2 : 0 ≤ capFactor r p δ := by unfold capFactor; positivity
    have h3 : p ≤ capScale r p δ := by
      rw [he]; exact le_add_of_nonneg_right (mul_nonneg h.hδ.le h2)
    exact ⟨p,1,le_rfl,h1,h3.trans hs,le_rfl,Or.inr (one_mul _),by simpa using h3⟩
  · let t := capFactor r p δ
    have h1' : capLog δ ≤ capLog p :=
      sub_le_sub_left (Real.log_le_log h.hp h1) _
    have h2 : 1 ≤ t :=
      le_min (by exact_mod_cast h.hr) ((le_div_iff₀ hd).mpr (by linarith))
    have h3 : δ*t ≤ capScale r p δ := by
      rw [he]; exact le_add_of_nonneg_left h.hp.le
    have h4 : δ ≤ 1/10^8 := (le_mul_of_one_le_right h.hδ.le h2).trans (h3.trans hs)
    refine ⟨δ,t,h1,le_rfl,h4,h2,?_,h3⟩
    rcases le_total (r:ℝ) (capLog p / capLog δ) with h5 | h5
    · exact Or.inl (min_eq_left h5)
    · exact Or.inr (by unfold t capFactor; rw [min_eq_right h5,div_mul_cancel₀ _ hd.ne'])

theorem cap_design (h : CapLayer n r p δ u) (hs : capScale r p δ ≤ 1/10^8) :
    Nonempty (CapDesign n r p δ) := by
  obtain ⟨d,t,hl,hh,h1,h2,h3,h4⟩ := design_numbers h hs
  have hd := h.hp.trans_le hl
  have ht : u ≤ 100*d*t := by
    linarith [h.compare.1,le_mul_of_one_le_right hd.le h2]
  obtain ⟨l,_,ha,hb⟩ := cap_round h.hu ht
  have hl' : (l:ℝ)*u ≤ (n:ℝ)*u := by
    have hr : (1:ℝ) ≤ r := by exact_mod_cast h.hr
    linarith [h.ratio]
  have hc : l ≤ (Finset.univ : Sample n).card := by
    rw [Finset.card_fin]
    exact_mod_cast le_of_mul_le_mul_right hl' h.hu
  obtain ⟨L,_,hL⟩ := Finset.exists_subset_card_eq hc
  refine ⟨⟨d,t,L,hl,hh,h1,h2,h3,h4,?_,?_⟩⟩
  · rw [hL,← h.ratio]
    linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)]
  · rw [hL,← h.ratio]
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)]

end NearCube
