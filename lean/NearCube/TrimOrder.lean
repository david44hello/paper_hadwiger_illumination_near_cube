-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Sampling
public import NearCube.LayerMarkov

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r j : ℕ} {μ : ℝ}

theorem trim_order (O : Sample n) (w : Fin n → ℝ) {m : ℕ} (hm : m ≤ O.card) :
    ∃ L : Sample n, L ⊆ O ∧ L.card = m ∧ ∀ i ∈ L, ∀ j ∈ O \ L, w i ≤ w j := by
  have hne : (O.powersetCard m).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_powersetCard]; exact Nat.choose_pos hm)
  obtain ⟨L, hL, hmin⟩ := Finset.exists_min_image (O.powersetCard m) (sampleSum w) hne
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hL
  refine ⟨L, hsub, hcard, ?_⟩
  intro i hi j hj
  let q : Exchange n := ⟨L, (i, j)⟩
  have hq : q ∈ exchanges O m :=
    Finset.mem_sigma.mpr ⟨hL, Finset.mem_product.mpr ⟨hi, hj⟩⟩
  have hrev : (reverseSwap q).1 ∈ O.powersetCard m :=
    (exchange_info (reverse_info hq).1).1
  have hle : sampleSum w L ≤ sampleSum w (reverseSwap q).1 := hmin _ hrev
  have heq : sampleSum w (reverseSwap q).1 = sampleSum w L - (w i - w j) :=
    exchange_sub w hq
  linarith

end NearCube
