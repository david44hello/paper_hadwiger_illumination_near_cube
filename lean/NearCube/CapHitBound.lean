-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CapHits
public import NearCube.ChooseBounds

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n s k : ℕ} {x : ℝ}

theorem cap_hit_bound (L : Sample n) (hk : k ≤ n) (hs : 1 ≤ s)
    (hx : 0 ≤ x) (hr : 4*(L.card:ℝ)*k ≤ x*n*s) (T : Finset (Sample n))
    (ht : ∀ A ∈ T, A.card = k ∧ s ≤ (A ∩ L).card) :
    (T.card:ℝ) ≤ x^s * n.choose k := by
  rcases T.eq_empty_or_nonempty with he | ⟨A,ha⟩
  · rw [he,Finset.card_empty,Nat.cast_zero]; positivity
  obtain ⟨hAk,hAs⟩ := ht A ha
  have hs' : s ≤ k := hAs.trans
    ((Finset.card_le_card Finset.inter_subset_left).trans hAk.le)
  have hL : s ≤ L.card := hAs.trans (Finset.card_le_card Finset.inter_subset_right)
  have hn := hs.trans (hs'.trans hk)
  have h1 : (T.card:ℝ) ≤ (L.card.choose s:ℝ) * (n-s).choose (k-s) := by
    have ht' : T.card ≤ L.card.choose s * (n-s).choose (k-s) := by
      apply le_trans _ (cap_hits L hs' hk)
      apply Finset.card_le_card
      intro B hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,(ht B hb).1⟩,(ht B hb).2⟩
    exact_mod_cast ht'
  have h2 := mul_le_mul (choose_root_upper hL) (cap_included hs' hk)
    (by positivity) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr s)
    (Nat.cast_nonneg (n.choose k))
  simp only [mul_pow] at h2 h3
  have hm : 0 < (s:ℝ)^s * (n:ℝ)^s := by positivity
  apply h1.trans
  apply le_of_mul_le_mul_left _ hm
  linarith only [h2,h3]

end NearCube
