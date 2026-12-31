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

private lemma outer_subset {s : Finset (Fin m)} {n : ℕ} (h : n ≤ s.card) :
    ∃ t : Finset (Fin m), t ⊆ s ∧ t.card = n := by
  induction n generalizing s with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    have hle : n ≤ (s.erase i).card := by
      rw [Finset.card_erase_of_mem hi]
      omega
    obtain ⟨t, ht, htn⟩ := ih hle
    have hit : i ∉ t := by
      intro hi'
      exact (Finset.mem_erase.mp (ht hi')).1 rfl
    refine ⟨insert i t, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxi | hxt
      · subst x
        exact hi
      · exact (Finset.mem_erase.mp (ht hxt)).2
    · rw [Finset.card_insert_of_notMem hit, htn]

private lemma outer_exchange (hk : 1 ≤ k) {O : Finset (Fin m)}
    (hO : O.card = 2 * k) {L : ℝ}
    (hl : ∀ J : Finset (Fin m), J.card = k → L ≤ ∑ i ∈ J, |u i|)
    (heq : ∀ J : Finset (Fin m), J ⊆ O → J.card = k →
      (∑ i ∈ J, |u i|) = L) :
    ∀ i ∈ O, ∀ j : Fin m, |u i| ≤ |u j| := by
  intro i hi j
  have hsize : k - 1 ≤ ((O.erase i).erase j).card := by
    have hi' := Finset.card_erase_of_mem hi
    by_cases hj : j ∈ O.erase i
    · rw [Finset.card_erase_of_mem hj]
      omega
    · have hsub : O.erase i ⊆ (O.erase i).erase j := by
        intro x hx
        apply Finset.mem_erase.mpr
        refine ⟨?_, hx⟩
        intro h
        subst x
        exact hj hx
      have hle := Finset.card_le_card hsub
      omega
  obtain ⟨B, hB, hBk⟩ := outer_subset hsize
  have hBi : B ⊆ O.erase i := by
    intro x hx
    exact (Finset.mem_erase.mp (hB hx)).2
  have hiB : i ∉ B := by
    intro h
    exact (Finset.mem_erase.mp (hBi h)).1 rfl
  have hjB : j ∉ B := by
    intro h
    exact (Finset.mem_erase.mp (hB h)).1 rfl
  have hsub : insert i B ⊆ O := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxi | hxB
    · subst x
      exact hi
    · exact (Finset.mem_erase.mp (hBi hxB)).2
  have hci : (insert i B).card = k := by
    rw [Finset.card_insert_of_notMem hiB]
    omega
  have hcj : (insert j B).card = k := by
    rw [Finset.card_insert_of_notMem hjB]
    omega
  have h1 := heq (insert i B) hsub hci
  have h2 := hl (insert j B) hcj
  rw [Finset.sum_insert hiB] at h1
  rw [Finset.sum_insert hjB] at h2
  linarith only [h1, h2]

theorem outer_average (hk : 1 ≤ k) (hm : m = 3*k) (hH : H.card = k)
    {L : ℝ} (hl : ∀ J : Finset (Fin m), J.card = k → L ≤ ∑ i ∈ J, |u i|) :
    2 * L ≤ (∑ i ∈ Hᶜ, |u i|) ∧
    ((∑ i ∈ Hᶜ, |u i|) = 2 * L →
      (∀ i ∉ H, (k:ℝ) * |u i| = L) ∧ (∀ i ∈ H, L ≤ (k:ℝ)*|u i|)) := by
  have hc : (Hᶜ).card = 2 * k := by
    rw [Finset.card_compl, Fintype.card_fin, hH]
    omega
  have hpart (J : Finset (Fin m)) (hJ : J ⊆ Hᶜ) (hJk : J.card = k) :
      L + (∑ i ∈ J, |u i|) ≤ ∑ i ∈ Hᶜ, |u i| := by
    have hrest : (Hᶜ \ J).card = k := by
      rw [Finset.card_sdiff_of_subset hJ, hc, hJk]
      omega
    calc
      L + (∑ i ∈ J, |u i|) ≤
          (∑ i ∈ Hᶜ \ J, |u i|) + (∑ i ∈ J, |u i|) :=
        add_le_add (hl (Hᶜ \ J) hrest) le_rfl
      _ = ∑ i ∈ Hᶜ, |u i| := Finset.sum_sdiff hJ
  obtain ⟨A, hA, hAk⟩ := outer_subset
    (show k ≤ (Hᶜ).card by omega)
  constructor
  · linarith only [hl A hAk, hpart A hA hAk]
  · intro htotal
    have heq (J : Finset (Fin m)) (hJ : J ⊆ Hᶜ) (hJk : J.card = k) :
        (∑ i ∈ J, |u i|) = L := by
      linarith only [hl J hJk, hpart J hJ hJk, htotal]
    have hmin := outer_exchange hk hc hl heq
    have hconst (i : Fin m) : (∑ _j ∈ A, |u i|) = (k : ℝ) * |u i| := by
      rw [Finset.sum_const, hAk, nsmul_eq_mul]
    constructor
    · intro i hi
      have hiO : i ∈ Hᶜ := Finset.mem_compl.mpr hi
      rw [← hconst i, ← heq A hA hAk]
      apply Finset.sum_congr rfl
      intro j hj
      exact le_antisymm (hmin i hiO j) (hmin j (hA hj) i)
    · intro i _
      rw [← hconst i, ← heq A hA hAk]
      apply Finset.sum_le_sum
      intro j hj
      exact hmin j (hA hj) i

end NearCube
