-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FewEntry
public import NearCube.FewMix
public import NearCube.NearMean

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem few_box (hr : 0 < r) (hu : r ≤ 0.005) (hx : x ∈ Q m)
    (hm : fewMiddle r x) (hd : δ ≤ 0.001) (ha : 0.2 ≤ α)
    (hc : scaledCore m α δ ⊆ F) (hf : Convex ℝ F) (hq : q ∈ F)
    (hw : ∀ i, r/4 < |x i| → x i = meshSign (w i) * |x i|)
    (hq' : ∀ i, |q i - signedVertex w i| ≤ 0.003) :
    box (x - (0.48:ℝ) • signedVertex (rotateSmall x w)) (r^2/4) ⊆ F := by
  apply few_mix hd ha hc hf hq (fun i => (few_entry hr hu hx hw hq' i).1) _ (by nlinarith)
  refine (Finset.sum_le_sum (fun i _ => (few_entry hr hu hx hw hq' i).2)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold fewMiddle at hm
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem few_plain (hr : 0 < r) (hu : r ≤ 0.005) (hx : x ∈ Q m)
    (hm : fewMiddle r x) (hd : δ ≤ 0.001) (ha : 0.2 ≤ α)
    (hc : scaledCore m α δ ⊆ F) (hf : Convex ℝ F) (hs : separated 5 C)
    (hy : gridSafe r x Y (lowBits r x)) (h0 : ∀ i ∈ lowBits r x, (Y i).2.val = 0)
    (h1 : ∀ i ∉ lowBits r x, meshLevel (Y i) = 1)
    (hN : 0 < N) (ht : 0 ≤ t) (hh : 4 ≤ (lowBits r x).card)
    (he : 0 < ε) (he' : ε ≤ 0.001) (hl : nearLaw F (sideLaw t Y) ε) :
    ∃ w ∉ C ∪ neighborsOf C, box (x - (0.48:ℝ) • signedVertex w) (r^2/4) ⊆ F := by
  obtain ⟨S,hS,hS'⟩ := side_free_half hN ht h0 h1 hs hh x
  obtain ⟨w,hw,q,hq,hq'⟩ := near_law_pick (side_nonneg ht Y) he hl hS
  obtain ⟨hw1,hw2⟩ := hS' w hw
  refine ⟨rotateSmall x w,hw2,few_box hr hu hx hm hd ha hc hf hq ?_
    (fun i => (hq' i).trans (by linarith))⟩
  intro i hi
  have hn : i ∉ lowBits r x := fun h => hi.not_ge (in_low.mp h)
  rw [in_free_cube.mp hw1 i hn]
  exact hy.2.2.2.1 i

end NearCube
