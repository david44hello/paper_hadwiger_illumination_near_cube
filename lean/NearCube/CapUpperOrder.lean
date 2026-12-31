-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CapPerLayer
public import NearCube.CapSplit

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {p δ u : ℝ}

theorem cap_series (k : ℕ) (hp : 0 < p) (hu : p ≤ 1) :
    (∑ j ∈ Finset.range k, (p/2)^(j+1)) ≤ p := by
  induction k with
  | zero => simpa using hp.le
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ' (p/2) (_+1),← Finset.mul_sum,pow_one]
    nlinarith

theorem cap_small_upper (C : CapDesign n r p δ) (h : CapLayer n r p δ u) :
    (capCount n p:ℝ) ≤ 804*capScale r p δ*n.choose r := by
  have hr := h.hr
  have hn := h.hn
  have hb : p ≤ capScale r p δ :=
    C.low.trans ((le_mul_of_one_le_right (h.hp.trans_le C.low).le C.large).trans C.price)
  have hsum : (∑ j ∈ Finset.range (n-r), ((C.atLayer (j+1)).card:ℝ)) ≤ p*n.choose r := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n-r), (p/2)^(j+1) * n.choose r := by
        apply Finset.sum_le_sum
        intro j hj
        have := Finset.mem_range.mp hj
        exact C.higher h (by omega) (by omega)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (cap_series _ h.hp h.compare.2.2) (by positivity)
  have hlow : (hammingVolume n (r-1):ℝ) ≤ 3*u*n.choose r := by
    have hh := (layer_compare n r hn).2.2
    rw [if_neg (show r ≠ 0 by omega),add_zero] at hh
    have h1 : (n:ℝ)*hammingVolume n (r-1) ≤ 3*r*(n.choose r:ℝ) := by exact_mod_cast hh
    rw [← h.ratio] at h1
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))
    linarith
  have hsplit : capCount n p ≤ hammingVolume n (r-1) +
      ∑ j ∈ Finset.range (n-r+1), (C.atLayer j).card :=
    (C.cost h).trans (cap_split _ _ hr (by omega))
  rw [Finset.sum_range_succ'] at hsplit
  have hh : (capCount n p:ℝ) ≤ hammingVolume n (r-1) +
      ((∑ j ∈ Finset.range (n-r), ((C.atLayer (j+1)).card:ℝ)) + (C.atLayer 0).card) := by
    exact_mod_cast hsplit
  linarith only [hh,hsum,hlow,C.central h,
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (n.choose r)),
    mul_le_mul_of_nonneg_right h.compare.1.le (Nat.cast_nonneg (n.choose r))]

theorem cap_upper_order (h : CapLayer n r p δ u) (hp : capRange p) (he : r = capRadius n p) :
    (capCount n p:ℝ) ≤ 10^8 * (capScale r p δ * hammingVolume n r) := by
  have hr := h.hr
  have hn := h.hn
  by_cases hs : capScale r p δ ≤ 1/10^8
  · obtain ⟨C⟩ := cap_design h hs
    have hv : (n.choose r:ℝ) ≤ hammingVolume n r := by
      exact_mod_cast (layer_compare n r hn).1
    have ht := cap_scale_pos h
    linarith only [cap_small_upper C h,mul_le_mul_of_nonneg_left hv ht.le,
      mul_nonneg ht.le (Nat.cast_nonneg (hammingVolume n r))]
  · have hc : (capCount n p:ℝ) ≤ hammingVolume n r := by
      rw [he]
      exact_mod_cast (cap_order (by omega : 0 < n) hp).2
    linarith only [hc,mul_le_mul_of_nonneg_right (not_le.mp hs).le
      (Nat.cast_nonneg (α := ℝ) (hammingVolume n r))]

end NearCube
