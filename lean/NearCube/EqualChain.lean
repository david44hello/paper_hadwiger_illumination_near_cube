-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EqualData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {H : Finset (Fin m)} {y : Euc m} {b v : Word m}
  {u : Coords m} {a : Word m → Coords m}

private lemma chain_corner (v : Word m) (i : Fin m) :
    2 * cubeCorner v i + diagonal v i = 1 := by
  change 2 * (if v i then (1 : ℝ) else 0) +
    (-(if v i then (1 : ℝ) else -1)) = 1
  cases h : v i <;> norm_num

private lemma chain_outer (p x d : ℝ) (ht : 2 * x + d = 1) :
    2 * (max p 0 - p * x) - p * d = |p| := by
  calc
    _ = 2 * max p 0 - p * (2 * x + d) := by ring
    _ = |p| := by
      rw [ht]
      rcases le_total 0 p with hp | hp
      · rw [max_eq_left hp, abs_of_nonneg hp]
        ring
      · rw [max_eq_right hp, abs_of_nonpos hp]
        ring

private lemma chain_entry (p x d : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hd : d = 1 ∨ d = -1) (ht₀ : 0 ≤ 2 * x + d) (ht₁ : 2 * x + d ≤ 2) :
    0 ≤ 2 * (max p 0 - p * x) - p * d ∧
    (2 * (max p 0 - p * x) - p * d = 0 →
      p ≠ 0 → x = 1/2 ∧ p * d = |p|) := by
  rcases le_total 0 p with hp | hp
  · have hfac : 2 * (p - p * x) - p * d = p * (2 - (2 * x + d)) := by
      ring
    rw [max_eq_left hp, abs_of_nonneg hp, hfac]
    refine ⟨mul_nonneg hp (sub_nonneg.mpr ht₁), ?_⟩
    intro hz hp0
    have ht := (mul_eq_zero.mp hz).resolve_left hp0
    rcases hd with hd | hd
    · exact ⟨by linarith only [ht, hd], by rw [hd, mul_one]⟩
    · exfalso
      linarith only [ht, hd, hx₁]
  · have hfac : 2 * (0 - p * x) - p * d = (-p) * (2 * x + d) := by
      ring
    rw [max_eq_right hp, abs_of_nonpos hp, hfac]
    refine ⟨mul_nonneg (neg_nonneg.mpr hp) ht₀, ?_⟩
    intro hz hp0
    have ht := (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hp0)
    rcases hd with hd | hd
    · exfalso
      linarith only [ht, hd, hx₀]
    · exact ⟨by linarith only [ht, hd], by rw [hd, mul_neg_one]⟩

private lemma chain_zero_of_sum {s : Finset (Fin m)} {f : Fin m → ℝ}
    (hn : ∀ i, 0 ≤ f i) (hs : (∑ i ∈ s, f i) ≤ 0)
    (i : Fin m) (hi : i ∈ s) : f i = 0 := by
  have hle : f i ≤ ∑ j ∈ s, f j :=
    Finset.single_le_sum (fun j _ => hn j) hi
  exact le_antisymm (hle.trans hs) (hn i)

theorem equal_chain (hk : 1 ≤ k) (hm : m = 3*k) (hH : H.card = k)
    (hy : y ∈ unitCube m) (he : atEnds H b y) (hv : nearby y v) (hb : outerMatch H b v)
    (hne : u ≠ 0) (hf : 0 ≤ form u (diagonal v))
    (ho : 2 * loss u y ≤ ∑ i ∈ Hᶜ, |u i|) :
    0 < loss u y ∧ form u (diagonal v) = 0 ∧ (∑ i ∈ Hᶜ, |u i|) = 2*loss u y ∧
    ∀ i ∈ H, u i ≠ 0 → y i = 1/2 ∧ u i * diagonal v i = |u i| := by
  let g : Fin m → ℝ := fun i =>
    2 * (max (u i) 0 - u i * y i) - u i * diagonal v i
  have hcoord : ∀ i, 0 ≤ g i ∧
      (g i = 0 → u i ≠ 0 → y i = 1/2 ∧ u i * diagonal v i = |u i|) := by
    intro i
    have ht := abs_le.mp (hv i)
    have hc := chain_corner v i
    exact chain_entry (u i) (y i) (diagonal v i) (hy i).1 (hy i).2
      (diagonal_entry v i) (by linarith only [ht.1, hc])
      (by linarith only [ht.2, hc])
  have hg : ∀ i, 0 ≤ g i := fun i => (hcoord i).1
  have htotal : (∑ i, g i) = 2 * loss u y - form u (diagonal v) := by
    rw [loss, form_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hout : (∑ i ∈ Hᶜ, g i) = ∑ i ∈ Hᶜ, |u i| := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : i ∉ H := Finset.mem_compl.mp hi
    have hyi : y i = cubeCorner v i := by
      rw [he i hi']
      change (if b i then (1 : ℝ) else 0) = (if v i then (1 : ℝ) else 0)
      rw [hb i hi']
    exact chain_outer (u i) (y i) (diagonal v i) (by
      rw [hyi]
      exact chain_corner v i)
  have hsplit : (∑ i ∈ H, g i) + (∑ i ∈ Hᶜ, |u i|) =
      2 * loss u y - form u (diagonal v) := by
    rw [← hout, Finset.sum_add_sum_compl]
    exact htotal
  have hnonneg : 0 ≤ ∑ i ∈ H, g i :=
    Finset.sum_nonneg fun i _ => hg i
  have hin : (∑ i ∈ H, g i) ≤ 0 := by
    linarith only [hsplit, hf, ho]
  have hform : form u (diagonal v) = 0 := by
    linarith only [hsplit, hf, ho, hnonneg]
  have heq : (∑ i ∈ Hᶜ, |u i|) = 2 * loss u y := by
    linarith only [hsplit, hf, ho, hnonneg]
  refine ⟨?_, hform, heq, ?_⟩
  · by_contra h
    have hle : (∑ i, g i) ≤ 0 := by
      linarith only [htotal, hf, le_of_not_gt h]
    have hall : ∀ i, u i * diagonal v i = |u i| := by
      intro i
      by_cases hi : u i = 0
      · simp [hi]
      · exact ((hcoord i).2
          (chain_zero_of_sum hg hle i (Finset.mem_univ i)) hi).2
    have habs : (∑ i, |u i|) = 0 := by
      simpa only [form_apply, hall] using hform
    apply hne
    funext i
    change u i = 0
    exact abs_eq_zero.mp (chain_zero_of_sum (f := fun j => |u j|)
      (fun j => abs_nonneg (u j)) habs.le i (Finset.mem_univ i))
  · intro i hi
    exact (hcoord i).2 (chain_zero_of_sum hg hin i hi)

end NearCube
