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

theorem light_share (L : Sample n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hne : 0 < L.card) (hj : 1 ≤ j) (hm : 8 * L.card ≤ (j:ℝ) * sampleSum (fun i => 1-w i) L) :
    4 * (L.powersetCard j).card ≤ j * ((L.powersetCard j).filter
      fun A => sampleSum w A ≤ (j:ℝ)-4).card := by
  let T := L.powersetCard j
  let G := T.filter fun A => sampleSum w A ≤ (j:ℝ)-4
  let v := fun i => 1-w i
  have hh : (L.card:ℝ)*(∑ A ∈ T, sampleSum v A) =
      T.card*(j:ℝ)*sampleSum v L := layer_total L j v
  have h1 : 8*(T.card:ℝ) ≤ ∑ A ∈ T, sampleSum v A := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < L.card by positivity)
    change 8 * L.card ≤ (j:ℝ) * sampleSum v L at hm
    linarith only [hh,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg T.card)]
  have h2 : (∑ A ∈ T, sampleSum v A) ≤ T.card*4+(G.card:ℝ)*j := by
    calc
      _ ≤ ∑ A ∈ T, (4+(if sampleSum w A ≤ (j:ℝ)-4 then (j:ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro A ha
        have he : sampleSum v A = (j:ℝ) - sampleSum w A := by
          simp [sampleSum,v,Finset.sum_sub_distrib,(Finset.mem_powersetCard.mp ha).2]
        have h0 : 0 ≤ sampleSum w A := Finset.sum_nonneg fun i _ => hw i
        split <;> linarith
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
          nsmul_eq_mul,nsmul_eq_mul]
  have h3 : 4*(T.card:ℝ) ≤ (j:ℝ)*G.card := by linarith
  change 4*T.card ≤ j*G.card
  exact_mod_cast h3

end NearCube
