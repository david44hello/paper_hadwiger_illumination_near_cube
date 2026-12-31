-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.HalfData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

private lemma endpoint_contradiction {x m : Coords n} (h : fails x m)
    (t : ℝ) (ht : 0 < t) (i j : Fin n) (c : ℝ)
    (hc : 0 ≤ c) (hc' : c < 0.29)
    (hoff : ∀ k, k ≠ j →
      |x k - t * m k| ≤ 1/2 + (if k = i then c else 0))
    (hj : |x j - t * m j| < 1/2 + (0.29 - c)) : False := by
  let f : Fin n → ℝ := fun k => max (|x k - t * m k| - 1/2) 0
  have hs : 0.29 ≤ c + f j := by
    calc
      0.29 ≤ ∑ k, f k := h t ht
      _ ≤ ∑ k : Fin n, ((if k = i then c else 0) +
          (if k = j then f j else 0)) := by
        apply Finset.sum_le_sum
        intro k _
        have hk : 0 ≤ (if k = i then c else 0) := by
          split
          · exact hc
          · exact le_rfl
        by_cases hkj : k = j
        · subst k
          rw [if_pos rfl]
          exact le_add_of_nonneg_left hk
        · rw [if_neg hkj, add_zero]
          dsimp only [f]
          refine max_le ?_ hk
          linarith only [hoff k hkj]
      _ = c + f j := by simp [Finset.sum_add_distrib]
  have hlt : f j < 0.29 - c := by
    dsimp only [f]
    apply max_lt
    · linarith only [hj]
    · exact sub_pos.mpr hc'
  linarith only [hs, hlt]

private lemma endpoint_half_interval {u : ℝ} (hu : |u| ≤ 1) (hu0 : 0 ≤ u) :
    |u - 1/2| ≤ 1/2 := by
  apply abs_le.mpr
  constructor
  · linarith only [hu0]
  · linarith only [(abs_le.mp hu).2]

private lemma endpoint_positive {x : Coords n} (hx : ∀ l, |x l| ≤ 1)
    {i : Fin n} (hf : endpointTests x i) : 0 < x i := by
  by_contra! hi
  have hother : ∀ j, j ≠ i → 0.3549 ≤ x j := by
    intro j hji
    by_contra! hj
    refine endpoint_contradiction (hf.2.2 j hji true) (1/2) (by norm_num)
      i j 0.225 (by norm_num) (by norm_num) ?_ ?_
    · intro k hkj
      by_cases hki : k = i
      · subst k
        apply abs_le.mpr
        constructor <;> norm_num [neighbor] <;>
          linarith only [hi, (abs_le.mp (hx i)).1]
      · simpa [neighbor, hki, hkj] using
          endpoint_half_interval (hx k) (hf.1 k hki)
    · apply abs_lt.mpr
      norm_num at hj
      constructor <;> norm_num [neighbor, hji] <;>
        linarith only [hj, hf.1 j hji]
  refine endpoint_contradiction hf.2.1 0.8548 (by norm_num)
    i i 0 le_rfl (by norm_num) ?_ ?_
  · intro k hki
    have hk := hother k hki
    norm_num at hk
    apply abs_le.mpr
    constructor <;> norm_num [shared, hki] <;>
      linarith only [hk, (abs_le.mp (hx k)).2]
  · apply abs_lt.mpr
    constructor <;> norm_num [shared] <;>
      linarith only [hi, (abs_le.mp (hx i)).1]

private lemma endpoint_half_bound {x m : Coords n} (hx : ∀ l, |x l| ≤ 1)
    (hnonneg : ∀ l, 0 ≤ x l) (j : Fin n) (h : fails x m)
    (hj : m j ≤ 0) (hm : ∀ k, k ≠ j → m k = 1) :
    0.79 + (1/2) * m j ≤ x j := by
  by_contra! hlt
  refine endpoint_contradiction h (1/2) (by norm_num)
    j j 0 le_rfl (by norm_num) ?_ ?_
  · intro k hkj
    rw [hm k hkj, mul_one, if_neg hkj, add_zero]
    exact endpoint_half_interval (hx k) (hnonneg k)
  · apply abs_lt.mpr
    norm_num at hlt
    constructor <;> norm_num <;> linarith only [hlt, hj, hnonneg j]

theorem endpoint_depth {x : Coords n} (hx : ∀ l, |x l| ≤ 1) {i : Fin n}
    (hf : endpointTests x i) :
    0.667 ≤ x i ∧ ∀ j, 0.645 ≤ x j := by
  have hnonneg : ∀ k, 0 ≤ x k := by
    intro k
    by_cases hki : k = i
    · subst k
      exact (endpoint_positive hx hf).le
    · exact hf.1 k hki
  have hi : 0.667 ≤ x i := by
    have h := endpoint_half_bound hx hnonneg i hf.2.1
      (by norm_num [shared])
      (by intro k hk; simp [shared, hk])
    norm_num [shared] at h ⊢
    exact h
  refine ⟨hi, ?_⟩
  intro j
  by_cases hji : j = i
  · subst j
    norm_num at hi ⊢
    linarith only [hi]
  · have h := endpoint_half_bound hx hnonneg j (hf.2.2 j hji false)
      (by norm_num [neighbor, hji])
      (by
        intro k hkj
        by_cases hki : k = i <;> simp [neighbor, hki, hkj])
    norm_num [neighbor, hji] at h ⊢
    exact h

end NearCube
