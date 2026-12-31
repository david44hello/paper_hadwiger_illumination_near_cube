-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialData
public import NearCube.LayerMarkov

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

private lemma trial_average_arith {a b C T S : ℝ} (hC : 0 < C) (hb : 0 ≤ b)
    (hab : b < a) (ht : 3*a ≤ 7*b) (hT : T < C * (1/2))
    (h : (a - b) * T = C * b * S) : S < 2/3 := by
  by_contra hcon
  have hS : 2/3 ≤ S := not_lt.mp hcon
  have h1 : (a - b) * T < (a - b) * (C * (1/2)) :=
    mul_lt_mul_of_pos_left hT (sub_pos.mpr hab)
  have h2 : C * b * (2/3) ≤ C * b * S :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hC.le hb)
  have h3 : C * (3*a) ≤ C * (7*b) :=
    mul_le_mul_of_nonneg_left ht hC.le
  nlinarith [h1, h2, h3, h]

theorem trial_average {D : Word m → Coords m} (hk : 1 ≤ k) (hm : 2*k < m)
    (ht : 3*m ≤ 7*k) (hD : trialWeights D) (hw : tightWeights D k)
    (v : Word m) (H : Finset (Fin m)) (hH : H.card = k) :
    1/3 < ∑ i ∈ H, D v i := by
  have hkm : k ≤ m := by omega
  have hcard : (Hᶜ : Finset (Fin m)).card = m - k := by
    rw [Finset.card_compl, Fintype.card_fin, hH]
  have hcardR : ((Hᶜ : Finset (Fin m)).card : ℝ) = (m : ℝ) - (k : ℝ) := by
    rw [hcard, Nat.cast_sub hkm]
  have hle : k ≤ (Hᶜ : Finset (Fin m)).card := by
    rw [hcard]
    omega
  have hne : ((Hᶜ : Finset (Fin m)).powersetCard k).Nonempty :=
    Finset.powersetCard_nonempty.mpr hle
  have hC : (0 : ℝ) < (((Hᶜ : Finset (Fin m)).powersetCard k).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hlt : (∑ A ∈ (Hᶜ : Finset (Fin m)).powersetCard k, ∑ i ∈ A, D v i) <
      ∑ _A ∈ (Hᶜ : Finset (Fin m)).powersetCard k, (1/2 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne
      (fun A hA => hw v A (Finset.mem_powersetCard.mp hA).2)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have htot := layer_total (Hᶜ : Finset (Fin m)) k (D v)
  rw [hcardR] at htot
  have hkmR : (k : ℝ) < (m : ℝ) := by
    have h : k < m := by omega
    exact_mod_cast h
  have htR : 3 * (m : ℝ) ≤ 7 * (k : ℝ) := by exact_mod_cast ht
  have hS : (∑ i ∈ (Hᶜ : Finset (Fin m)), D v i) < 2/3 :=
    trial_average_arith hC (Nat.cast_nonneg k) hkmR htR hlt htot
  have hsum : (∑ i ∈ H, D v i) + (∑ i ∈ (Hᶜ : Finset (Fin m)), D v i) = 1 := by
    rw [Finset.sum_add_sum_compl]
    exact hD.2 v
  linarith

end NearCube
