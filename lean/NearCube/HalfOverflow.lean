-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.HalfData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

private lemma half_approx (a : ℝ) :
    ∃ b : ℝ, |b| ≤ 1/2 ∧ |a - b| ≤ max (|a| - 1/2) 0 := by
  rcases le_or_gt |a| (1/2) with h | h
  · refine ⟨a, h, ?_⟩
    rw [sub_self, abs_zero]
    exact le_max_right _ _
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha] at h
    refine ⟨1/2, by norm_num, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h.le), abs_of_nonneg ha]
    exact le_max_left _ _
  · rw [abs_of_nonpos ha] at h
    refine ⟨-(1/2), by norm_num, ?_⟩
    apply le_trans _ (le_max_left _ _)
    rw [abs_of_nonpos (show a - -(1/2) ≤ 0 by linarith), abs_of_nonpos ha]
    linarith

private lemma inward_coord_abs (w : Word n) (x : Euc n) (m : Coords n)
    (t : ℝ) (i : Fin n) :
    |(x + t • inward w m) i| = |reflectAt w x i - t * m i| := by
  change |x i + t * (-(signedVertex w i * m i))| =
    |signedVertex w i * x i - t * m i|
  have hs : signedVertex w i = (if w i then (1 : ℝ) else -1) := rfl
  rw [hs]
  split
  · rw [show x i + t * (-(1 * m i)) = 1 * x i - t * m i by ring]
  · rw [show x i + t * (-(-1 * m i)) = -(-1 * x i - t * m i) by ring,
      abs_neg]

private lemma interior_of_half_dist {radius : ℝ} {K : Set (Euc n)}
    (hin : thickHalf n radius ⊆ K) {u y : Euc n}
    (hy : y ∈ box (0 : Euc n) (1/2))
    (hd : ∑ i, |u i - y i| < radius) :
    u ∈ interior K := by
  have hc : Continuous (fun z : Euc n => ∑ i, |z i - y i|) := by
    apply continuous_finsetSum
    intro i _
    have hi : Continuous (fun z : Euc n => z i) :=
      (EuclideanSpace.proj i).continuous
    exact (hi.sub continuous_const).abs
  have ho : IsOpen {z : Euc n | ∑ i, |z i - y i| < radius} :=
    isOpen_lt hc continuous_const
  refine mem_interior.mpr ⟨_, ?_, ho, hd⟩
  intro z hz
  change ∑ i, |z i - y i| < radius at hz
  exact hin ⟨y, hy, hz.le⟩

lemma interior_of_overflow_lt {radius : ℝ} {K : Set (Euc n)}
    (hin : thickHalf n radius ⊆ K)
    {w : Word n} {x : Euc n} {m : Coords n} {t : ℝ}
    (h : overflow (reflectAt w x) m t < radius) :
    x + t • inward w m ∈ interior K := by
  let u : Euc n := x + t • inward w m
  choose b hb hd using fun i : Fin n => half_approx (u i)
  let y : Euc n := WithLp.toLp 2 b
  have hy : y ∈ box (0 : Euc n) (1/2) := by
    intro i
    change |b i - (0 : ℝ)| ≤ 1/2
    rw [sub_zero]
    exact hb i
  have hdist : ∑ i, |u i - y i| ≤ overflow (reflectAt w x) m t := by
    unfold overflow
    apply Finset.sum_le_sum
    intro i _
    have hi : |u i| = |reflectAt w x i - t * m i| :=
      inward_coord_abs w x m t i
    rw [← hi]
    exact hd i
  exact interior_of_half_dist hin hy (lt_of_le_of_lt hdist h)

theorem overflow_fails {K : Set (Euc n)} (hin : thickHalf n 0.29 ⊆ K)
    {w : Word n} {x : Euc n} (hx : x ∈ frontier K) {m : Coords n}
    (miss : ¬ Illuminates K (inward w m) x) :
    fails (reflectAt w x) m := by
  intro t ht
  apply le_of_not_gt
  intro h
  have hu : x + t • inward w m ∈ interior K :=
    interior_of_overflow_lt hin h
  apply miss
  refine ⟨?_, t, ht, hu⟩
  intro hzero
  rw [hzero, smul_zero, add_zero] at hu
  exact hx.2 hu

end NearCube
