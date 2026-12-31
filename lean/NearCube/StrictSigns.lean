-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem strict_signs {m k : ℕ} (hk : 1 ≤ k) (hm : 3*k < m) {F : Set (Euc m)}
    (hc : Convex ℝ F)
    (core : ∀ c : Euc m, (∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) →
      (k : ℝ) < ∑ i, endpointDist (c i) → c ∈ interior F)
    {z : Euc m} (H : Finset (Fin m)) (hH : H.card = k) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (x y : Euc m) (hx : x ∈ F) (hy : y ∈ unitCube m)
    (hz : z = t • x + (1-t) • y) (he : ∀ i ∉ H, y i = 0 ∨ y i = 1) :
    ∃ w : Word m, Illuminates F (diagonal w) z := by
  let O : Finset (Fin m) := Hᶜ
  have hO : O.card = m - k := by
    simp [O, Finset.card_compl, hH]
  have hk0 : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hsize : 2 * (k : ℝ) < (O.card : ℝ) := by
    exact_mod_cast (show 2 * k < O.card by omega)
  have hOpos : (0 : ℝ) < (O.card : ℝ) := by
    linarith
  have hratio : (k : ℝ) / (O.card : ℝ) < 1 / 2 := by
    rw [div_lt_iff₀ hOpos]
    linarith
  obtain ⟨s, hslo, hshi⟩ := exists_between hratio
  have hs : 0 < s := lt_trans (div_pos hk0 hOpos) hslo
  have hmass : (k : ℝ) < s * (O.card : ℝ) :=
    (div_lt_iff₀ hOpos).mp hslo
  let w : Word m := fun i => if (1 : ℝ) / 2 ≤ y i then true else false
  let c : Euc m := y + s • diagonal w
  have hval (i : Fin m) :
      c i = if (1 : ℝ) / 2 ≤ y i then y i - s else y i + s := by
    change y i + s * (-(if w i then (1 : ℝ) else -1)) = _
    by_cases h : (1 : ℝ) / 2 ≤ y i
    · simp only [w, if_pos h]
      simp [sub_eq_add_neg]
    · simp only [w, if_neg h]
      simp
  have hcoords : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    have hyi : y i ∈ Set.Icc (0 : ℝ) 1 := hy i
    obtain ⟨hy0, hy1⟩ := hyi
    rw [hval i]
    split <;> constructor <;> linarith
  have hdist : ∀ i ∈ O, s ≤ endpointDist (c i) := by
    intro i hi
    have hi' : i ∉ H := Finset.mem_compl.mp hi
    rw [endpointDist, hval i]
    rcases he i hi' with hi0 | hi1
    · rw [hi0, if_neg (by norm_num : ¬ (1 : ℝ) / 2 ≤ 0)]
      exact le_min (by linarith) (by linarith)
    · rw [hi1, if_pos (by norm_num : (1 : ℝ) / 2 ≤ 1)]
      exact le_min (by linarith) (by linarith)
  have hsum : (k : ℝ) < ∑ i, endpointDist (c i) := by
    calc
      (k : ℝ) < s * (O.card : ℝ) := hmass
      _ = ∑ _i ∈ O, s := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ O, endpointDist (c i) :=
        Finset.sum_le_sum hdist
      _ ≤ ∑ i, endpointDist (c i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ O)
        intro i _ _
        exact le_min (hcoords i).1.le (sub_nonneg.mpr (hcoords i).2.le)
  have hci : c ∈ interior F := core c hcoords hsum
  have hw : diagonal w ≠ 0 := by
    intro h
    let i : Fin m := ⟨0, by omega⟩
    have hi := congrArg (fun v : Euc m => v i) h
    change -(if w i then (1 : ℝ) else -1) = 0 at hi
    split at hi <;> norm_num at hi
  have htpos : 0 < 1 - t := by linarith
  refine ⟨w, hw, (1 - t) * s, mul_pos htpos hs, ?_⟩
  rw [hz, mul_smul, add_assoc, ← smul_add]
  change t • x + (1 - t) • c ∈ interior F
  have hmix : t • x + (1 - t) • c = x + (1 - t) • (c - x) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [hmix]
  refine Illuminates.mono hc hx (show (0 : ℝ) < 1 by norm_num) ?_ htpos
    (by linarith)
  rw [one_smul, add_comm, sub_add_cancel]
  exact hci

end NearCube
