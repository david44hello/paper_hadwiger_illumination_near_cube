-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private theorem card_lt_layers (n k : ℕ) :
    (Finset.univ.filter fun A : Finset (Fin n) => A.card < k).card =
      ∑ j ∈ Finset.range k, Nat.choose n j := by
  let layer : ℕ → Finset (Finset (Fin n)) :=
    fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))
  have heq :
      (Finset.univ.filter fun A : Finset (Fin n) => A.card < k) =
        (Finset.range k).biUnion layer := by
    ext A
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨_, hA⟩
      exact ⟨A.card, Finset.mem_range.mpr hA,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    · rintro ⟨j, hj, hAj⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [layer] at hAj
      rw [(Finset.mem_powersetCard.mp hAj).2]
      exact Finset.mem_range.mp hj
  have hd : (↑(Finset.range k) : Set ℕ).PairwiseDisjoint layer := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro A hAi hAj
    dsimp only [layer] at hAi hAj
    exact hij ((Finset.mem_powersetCard.mp hAi).2.symm.trans
      (Finset.mem_powersetCard.mp hAj).2)
  rw [heq, Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [layer]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem cap_count_bounds {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) :
    1 ≤ capCount n p ∧
      capCount n p ≤ hammingVolume n (⌈(n : ℝ) * p⌉₊ - 1) := by
  let sizes : Set ℕ :=
    {a : ℕ | ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (Finset.univ.filter fun A : Finset (Fin n) => ∑ i ∈ A, w i < p).card = a}
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hceil : 0 < ⌈(n : ℝ) * p⌉₊ := by
    rw [Nat.lt_ceil, Nat.cast_zero]
    exact mul_pos hn' hp
  have hu : hammingVolume n (⌈(n : ℝ) * p⌉₊ - 1) ∈ sizes := by
    refine ⟨fun _ => (n : ℝ)⁻¹, fun _ => inv_nonneg.mpr hn'.le, ?_, ?_⟩
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hn'.ne'
    · unfold hammingVolume
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hceil), ← card_lt_layers]
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro A _
      rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
        div_lt_iff₀ hn', mul_comm p, Nat.lt_ceil]
  change 1 ≤ sInf sizes ∧
    sInf sizes ≤ hammingVolume n (⌈(n : ℝ) * p⌉₊ - 1)
  constructor
  · have hmin : sInf sizes ∈ sizes := Nat.sInf_mem ⟨_, hu⟩
    obtain ⟨w, _, _, hw⟩ := hmin
    rw [← hw]
    apply Finset.card_pos.mpr
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa using hp
  · refine csInf_le ?_ hu
    exact ⟨0, fun _ _ => Nat.zero_le _⟩

theorem cap_count_small {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hnp : n * p ≤ 1) :
    capCount n p = 1 := by
  obtain ⟨hl, hu⟩ := cap_count_bounds hn hp
  have hc : ⌈(n : ℝ) * p⌉₊ ≤ 1 := by
    rw [Nat.ceil_le, Nat.cast_one]
    exact hnp
  rw [Nat.sub_eq_zero_of_le hc] at hu
  exact le_antisymm (by simpa [hammingVolume] using hu) hl

theorem cap_count_uniform_upper {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) :
    capCount n p ≤ hammingVolume n (⌈(n : ℝ) * p⌉₊ - 1) := by
  exact (cap_count_bounds hn hp).2

end NearCube
