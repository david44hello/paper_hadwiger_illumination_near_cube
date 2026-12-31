-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LayerMarkov

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {p : ℝ}

theorem weight_layer (hn : 10^10 ≤ n) (hp : 1/4000 < p) (hp' : p ≤ 0.15)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (i : Fin n) (hi : 1/4000 < w i) (r : ℕ) (hr : (r:ℝ) < n*p) :
    Nat.choose (n-1) (r+10) ≤ 8000 *
      (Finset.univ.filter fun A : Finset (Fin n) => ∑ j ∈ A, w j < p).card := by
  let O : Finset (Fin n) := Finset.univ.erase i
  let T := O.powersetCard (r+10)
  let A := T.filter (fun U => ∑ j ∈ U, w j < p)
  have hc : O.card = n-1 := by simp [O]
  have hc' : (O.card:ℝ) = n-1 := by rw [hc,Nat.cast_sub (by omega),Nat.cast_one]
  have ht : T.card = (n-1).choose (r+10) := by simp [T,hc]
  have hv : (10000000000:ℝ) ≤ n := by exact_mod_cast hn
  have hu : (∑ j ∈ O, w j) ≤ 1 - 1/4000 := by
    have he := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
    rw [hs] at he
    unfold O; linarith
  have hnp : (10000000000:ℝ) * (1/4000) ≤ (n:ℝ)*p :=
    mul_le_mul hv hp.le (by norm_num) (by positivity)
  have hS : ((r+10:ℕ):ℝ) * (∑ j ∈ O, w j) ≤
      7999/8000 * O.card * p := by
    have hm := mul_le_mul_of_nonneg_left hu (show 0 ≤ (r:ℝ)+10 by positivity)
    rw [hc']
    push_cast
    linarith
  have he : (O.card : ℝ) * (∑ U ∈ T, ∑ j ∈ U, w j) =
      (T.card:ℝ) * ((r+10:ℕ):ℝ) * (∑ j ∈ O, w j) := layer_total O (r+10) w
  have hmark : (T.card:ℝ) * p ≤
      (∑ U ∈ T, ∑ j ∈ U, w j) + (A.card:ℝ)*p := layer_threshold T w hw p
  have h1 := mul_le_mul_of_nonneg_left hmark (show 0 ≤ (O.card:ℝ) by positivity)
  rw [mul_add,he] at h1
  have h2 := mul_le_mul_of_nonneg_left hS (show 0 ≤ (T.card:ℝ) by positivity)
  have h3 : (T.card:ℝ) * ((O.card:ℝ)*p) ≤ 8000 * A.card * ((O.card:ℝ)*p) := by
    linarith only [h1,h2]
  have hp0 : 0 < (O.card:ℝ)*p := mul_pos (by linarith) (by linarith)
  have hh : T.card ≤ 8000 * A.card := by exact_mod_cast le_of_mul_le_mul_right h3 hp0
  rw [← ht]
  refine hh.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  exact fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hU).2⟩

end NearCube
