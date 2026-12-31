-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.NearLaw
public import NearCube.FairArray

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F G : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y : Fin m → Mesh N} {w u : Word m} {S : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {P : Word m → ℝ} {c : Bool} {r t T ε η β : ℝ}

theorem near_law_mean (hN : 0 < N) (ht : 0 ≤ t) (hf : Convex ℝ F)
    (hl : nearLaw F (sideLaw t Y) ε) :
    ∃ q ∈ F, ∀ i, |q i - sidePoint t Y i| ≤ ε := by
  obtain ⟨e,_,he,hx⟩ := hl
  choose x hx hx' using hx
  refine ⟨∑ w, sideLaw t Y w • x w,hf.sum_mem (fun w _ => side_nonneg ht Y w)
    (side_total hN ht Y) (fun w _ => hx w),?_⟩
  intro i
  rw [coord_sum,← side_marginal hN ht,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ he)
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (side_nonneg ht Y _)]
  exact mul_le_mul_of_nonneg_left (hx' w i) (side_nonneg ht Y _)

theorem near_law_pick (hp : ∀ w, 0 ≤ P w) (hε : 0 < ε) (hl : nearLaw F P ε)
    (hs : 1/2 ≤ ∑ w ∈ S, P w) :
    ∃ w ∈ S, ∃ q ∈ F, ∀ i, |q i - signedVertex w i| ≤ 3*ε := by
  obtain ⟨e,hn,he,hx⟩ := hl
  have ht : ∃ w ∈ S, e w ≤ 3*ε := by
    by_contra! h
    have hh : (∑ w ∈ S, P w) * (3*ε) ≤ ε := by
      rw [Finset.sum_mul]
      apply le_trans _ he
      refine (Finset.sum_le_sum (fun w hw => mul_le_mul_of_nonneg_left (h w hw).le (hp w))).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ =>
        mul_nonneg (hp w) (hn w)
    nlinarith
  obtain ⟨w,hw,h⟩ := ht
  obtain ⟨x,hx,hx'⟩ := hx w
  exact ⟨w,hw,x,hx,fun i => (hx' i).trans h⟩

end NearCube
