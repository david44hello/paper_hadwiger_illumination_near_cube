-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

private lemma ratio_contact (d c : Fin n → ℝ) {k : Fin n} {b m : ℝ}
    (hk : k ≠ i) (hc : ∀ l, 0 < c l) (hb : 0 ≤ b) (hm : 0 < m)
    (hbad : c k * b < d k * m) :
    ∃ (j : Fin n) (t : ℝ), j ≠ i ∧ 0 < t ∧ 0 < d j ∧
      t * d j = c j ∧ t * b < m ∧ ∀ l, l ≠ i → t * d l ≤ c l := by
  have hdk : 0 < d k := by
    by_contra hn
    have hle := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hm.le
    exact (not_lt_of_ge (hle.trans (mul_nonneg (hc k).le hb))) hbad
  let S := Finset.univ.filter (fun l : Fin n => l ≠ i ∧ 0 < d l)
  have hkS : k ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hdk⟩
  obtain ⟨j, hjS, hmin⟩ :=
    Finset.exists_min_image S (fun l => c l / d l) ⟨k, hkS⟩
  obtain ⟨hji, hdj⟩ := (Finset.mem_filter.mp hjS).2
  have ht := div_pos (hc j) hdj
  refine ⟨j, c j / d j, hji, ht, hdj, div_mul_cancel₀ _ hdj.ne', ?_, ?_⟩
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hmin k hkS) hb) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hdk, mul_comm m (d k)]
    exact hbad
  · intro l hli
    by_cases hdl : 0 < d l
    · have hlS : l ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli, hdl⟩
      exact (le_div_iff₀ hdl).mp (hmin l hlS)
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le
        (le_of_not_gt hdl)).trans (hc l).le

private lemma ratio_shrink {t u d ε : ℝ} (ht : a < t)
    (hd : 0 < d) (hε : 0 < ε) (heq : t * d = r - u) :
    ∃ s : ℝ, a < s ∧ s < t ∧ r - ε ≤ u + s * d ∧ u + s * d ≤ r := by
  have hlo : (r - ε - u) / d < t := by
    apply (div_lt_iff₀ hd).mpr
    linarith only [hε, heq]
  obtain ⟨s, hs, hst⟩ := exists_between (max_lt ht hlo)
  have has : a < s := lt_of_le_of_lt (le_max_left _ _) hs
  have hds : (r - ε - u) / d < s :=
    lt_of_le_of_lt (le_max_right _ _) hs
  have hlow := (div_lt_iff₀ hd).mp hds
  have hupp := mul_lt_mul_of_pos_right hst hd
  refine ⟨s, has, hst, ?_, ?_⟩
  · linarith only [hlow]
  · linarith only [hupp, heq]

private lemma ratio_inside {s t u z : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hu : 0 ≤ u) (hur : u < r)
    (h : t * |z| ≤ r - u) :
    -r < u + s * z ∧ u + s * z ≤ r := by
  have hlt : |s * z| < r - u := by
    rw [abs_mul, abs_of_nonneg hs]
    by_cases hz : z = 0
    · rw [hz, abs_zero, mul_zero]
      exact sub_pos.mpr hur
    · exact (mul_lt_mul_of_pos_right hst (abs_pos.mpr hz)).trans_le h
  obtain ⟨hl, hh⟩ := abs_lt.mp hlt
  constructor <;> linarith only [hl, hh, hu]

theorem local_ratio (ho : K ⊆ Q n) (hp : strongLocal K w p r A γ)
    (hx : x ∈ K) (hA : 0 < A) (hA' : A < r) (hd : 0 < δ)
    (he : ∀ j, j ≠ i → depth w x j < r ∧ guardStep K w x i j r A δ)
    (hi : depth w p i ≤ depth w x i) :
    ∀ j, j ≠ i → |depth w x j - depth w p j| *
      min (r + depth w p i) (r - depth w p i + A) ≤
      (r - depth w p j) * (depth w x i - depth w p i) := by
  have hp0 : ∀ l, 0 ≤ depth w p l :=
    fun l => (depth_in_cube ho hp.1.1 w l).1
  have hpr : ∀ l, depth w p l < r := hp.1.2.1
  have hb : 0 ≤ depth w x i - depth w p i := sub_nonneg.mpr hi
  have hm : 0 < min (r + depth w p i) (r - depth w p i + A) := by
    exact lt_min (add_pos_of_pos_of_nonneg (hA.trans hA') (hp0 i))
      (add_pos (sub_pos.mpr (hpr i)) hA)
  intro k hki
  by_contra! hbad
  obtain ⟨j, t, hji, ht, hdj, hj, htb, hout⟩ :=
    ratio_contact (fun l => |depth w x l - depth w p l|)
      (fun l => r - depth w p l) hki
      (fun l => sub_pos.mpr (hpr l)) hb hm hbad
  change 0 < |depth w x j - depth w p j| at hdj
  change t * |depth w x j - depth w p j| = r - depth w p j at hj
  change ∀ l, l ≠ i →
    t * |depth w x l - depth w p l| ≤ r - depth w p l at hout
  rcases le_total (depth w x j) (depth w p j) with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdj hj
    obtain ⟨s, hs, hst, hlo, hhi⟩ := ratio_shrink ht hdj hA hj
    have hsbi : s * (depth w x i - depth w p i) < r + depth w p i :=
      (mul_le_mul_of_nonneg_right hst.le hb).trans_lt
        (htb.trans_le (min_le_left _ _))
    have hsb0 := mul_nonneg hs.le hb
    refine (hp.2 j).2 x hx s hs.le hlo hhi ?_
    intro l hlj
    simp only [ite_eq_right hlj, zero_sub, zero_add]
    by_cases hli : l = i
    · subst l
      have hident : s * (depth w p i - depth w x i) =
          -(s * (depth w x i - depth w p i)) := by ring
      rw [hident]
      constructor <;> linarith only [hsbi, hsb0, hpr i]
    · apply ratio_inside hs.le hst (hp0 l) (hpr l)
      rw [abs_sub_comm]
      exact hout l hli
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdj hj
    have ht1 : 1 < t := by
      by_contra hn
      have hmul := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hdj.le
      rw [one_mul] at hmul
      linarith only [hmul, hj, (he j hji).1]
    obtain ⟨s, hs, hst, hlo, hhi⟩ := ratio_shrink ht1 hdj hd hj
    have hs0 : 0 ≤ s := le_trans zero_le_one hs.le
    have hsbi : s * (depth w x i - depth w p i) <
        r - depth w p i + A :=
      (mul_le_mul_of_nonneg_right hst.le hb).trans_lt
        (htb.trans_le (min_le_right _ _))
    have hsb0 := mul_nonneg hs0 hb
    have hshift (l : Fin n) :
        depth w x l + (s - 1) * (depth w x l - depth w p l) =
          depth w p l + s * (depth w x l - depth w p l) := by
      ring
    refine (he j hji).2 p hp.1.1 (s - 1) (sub_nonneg.mpr hs.le) ?_ ?_ ?_
    · simpa only [hshift] using hlo
    · simpa only [hshift] using hhi
    · intro l hlj
      by_cases hli : l = i
      · subst l
        simp only [eq_self, ite_true, hshift]
        constructor <;> linarith only [hA', hp0 i, hsb0, hsbi]
      · simpa only [ite_eq_right hli, zero_sub, zero_add, hshift] using
          (ratio_inside hs0 hst (hp0 l) (hpr l) (hout l hli))

end NearCube
