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

private lemma local_depth_dist (w : Word n) (x p : Euc n) (l : Fin n) :
    |x l - p l| = |depth w x l - depth w p l| := by
  have hs : |signedVertex w l| = 1 := by
    change |(if w l then (1 : ℝ) else -1)| = 1
    split <;> simp
  have heq : depth w x l - depth w p l =
      -(signedVertex w l * (x l - p l)) := by
    unfold depth reflectAt
    ring
  rw [heq, abs_neg, abs_mul, hs, one_mul]

private lemma local_metric_scale
    (hm : modelParams r a A h δ γ η C q β)
    {s u : ℝ} (hs : 0 ≤ s) (hs' : s ≤ γ) (hu : 0 ≤ u) :
    0 < min (r + s) (r - s + A) ∧
      r - u ≤ C * min (r + s) (r - s + A) := by
  rcases hm with
    ⟨hr, _, hA, _, _, hγ, _, hC, _, _⟩ |
    ⟨hr, _, hA, _, _, hγ, _, hC, _, _⟩
  · have h₀ := root_interval.1
    have h₁ := root_interval.2
    rw [← hr] at h₀ h₁
    norm_num at h₀ h₁ hA hγ
    have hD : (527 : ℝ) / 1000 ≤ min (r + s) (r - s + A) := by
      apply le_min
      · linarith only [h₀, hs]
      · linarith only [h₀, hs', hγ, hA]
    constructor
    · exact lt_of_lt_of_le (by norm_num) hD
    · rw [hC]
      norm_num
      linarith only [hD, h₁, hu]
  · norm_num at hA hγ
    have hD : (378 : ℝ) / 1000 ≤ min (r + s) (r - s + A) := by
      apply le_min
      · linarith only [hr, hs]
      · linarith only [hr, hs', hγ, hA]
    constructor
    · exact lt_of_lt_of_le (by norm_num) hD
    · rw [hC]
      norm_num
      linarith only [hD, hr, hu]

private lemma local_metric_small_depth
    (hm : modelParams r a A h δ γ η C q β)
    {s t u z : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hu : u ≤ γ)
    (ha : a = 0) (ht : t < 0.054)
    (hrat : |z - u| * min (r + s) (r - s + A) ≤
      (r - u) * (t - s)) :
    z ≤ η := by
  rcases hm with
    ⟨hr, _, hA, _, _, hγ, hη, _, _, _⟩ |
    ⟨_, ha', _⟩
  · have h₀ := root_interval.1
    have h₁ := root_interval.2
    rw [← hr] at h₀ h₁
    rw [hγ] at hu
    norm_num at h₀ h₁ hA hu ht
    have hrpos : 0 < r := by linarith only [h₀]
    have hD : r ≤ min (r + s) (r - s + A) := by
      apply le_min
      · linarith only [hs]
      · linarith only [hst, ht, hA]
    have hts : t - s ≤ 27 / 500 := by
      linarith only [hs, ht]
    have hu' : u ≤ 9 / 25 := by
      linarith only [hu]
    have hru : 0 ≤ r - u := by
      linarith only [h₀, hu']
    have hdiff : (z - u) * r ≤ (r - u) * (27 / 500) := by
      calc
        (z - u) * r ≤ |z - u| * r :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hrpos.le
        _ ≤ |z - u| * min (r + s) (r - s + A) :=
          mul_le_mul_of_nonneg_left hD (abs_nonneg _)
        _ ≤ (r - u) * (t - s) := hrat
        _ ≤ (r - u) * (27 / 500) :=
          mul_le_mul_of_nonneg_left hts hru
    have hcoef : 0 ≤ r - 27 / 500 := by
      linarith only [h₀]
    rw [hη]
    refine le_of_mul_le_mul_left ?_ hrpos
    calc
      r * z = r * u + (z - u) * r := by ring
      _ ≤ r * u + (r - u) * (27 / 500) :=
        add_le_add le_rfl hdiff
      _ = (r - 27 / 500) * u + r * (27 / 500) := by ring
      _ ≤ (r - 27 / 500) * (9 / 25) + r * (27 / 500) :=
        add_le_add (mul_le_mul_of_nonneg_left hu' hcoef) le_rfl
      _ ≤ r * 0.393 := by
        norm_num
        linarith only [h₁]
  · rw [ha] at ha'
    norm_num at ha'

theorem local_metric (ho : K ⊆ Q n) (hp : strongLocal K w p r A γ)
    (hx : x ∈ K) (hm : modelParams r a A h δ γ η C q β)
    (hi : depth w p i ≤ depth w x i)
    (he : ∀ j, j ≠ i → depth w x j ≤ η ∨ (a = 0 ∧ depth w x i < 0.054))
    (hrat : ∀ j, j ≠ i → |depth w x j - depth w p j| *
      min (r + depth w p i) (r - depth w p i + A) ≤
      (r - depth w p j) * (depth w x i - depth w p i)) :
    ∀ l, l ≠ i → |x l - p l| ≤ C * (depth w x i - depth w p i) ∧ depth w x l ≤ η := by
  intro l hl
  have hpi := (depth_in_cube ho hp.1.1 w i).1
  have hpl := (depth_in_cube ho hp.1.1 w l).1
  have hb : 0 ≤ depth w x i - depth w p i := sub_nonneg.mpr hi
  obtain ⟨hD, hscale⟩ :=
    local_metric_scale hm hpi (hp.2 i).1 hpl
  constructor
  · rw [local_depth_dist w x p l]
    refine le_of_mul_le_mul_right ?_ hD
    calc
      |depth w x l - depth w p l| *
          min (r + depth w p i) (r - depth w p i + A) ≤
          (r - depth w p l) * (depth w x i - depth w p i) :=
        hrat l hl
      _ ≤ (C * min (r + depth w p i) (r - depth w p i + A)) *
          (depth w x i - depth w p i) :=
        mul_le_mul_of_nonneg_right hscale hb
      _ = C * (depth w x i - depth w p i) *
          min (r + depth w p i) (r - depth w p i + A) := by ring
  · rcases he l hl with hle | ⟨ha, ht⟩
    · exact hle
    · exact local_metric_small_depth hm hpi hi (hp.2 l).1 ha ht (hrat l hl)

end NearCube
