-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OppositeScale

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {f g : Word m → Fin m}

variable {y : Euc m} {E : Fin m → ℝ} {δ ε : ℝ} {S : Finset (Fin m)}

def pairEta (m : ℕ) : ℝ := 1 / (64*(m:ℝ)^2)

theorem pair_eta (hm : 1 ≤ m) : 0 < pairEta m ∧ pairEta m ≤ 1/64 ∧
    (m:ℝ)^2 * pairEta m = 1/64 := by
  unfold pairEta
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  field_simp

theorem pair_margin (hk : 31 ≤ k) (hm : m = 3*k) (hq : q = pairBits k)
    (hd : 0 ≤ δ) (h : (((k-q+1:ℕ):ℝ))*δ ≤ 1/2+pairEta m) :
    δ ≤ 1/8 ∧ (q+3:ℝ)*δ + m*pairEta m < 1/2 := by
  unfold pairBits at hq
  let t := ((k-q+1:ℕ):ℝ)
  obtain ⟨he,he',heq⟩ := pair_eta (by omega : 1 ≤ m)
  have h1 : 16 ≤ t := by unfold t; exact_mod_cast (show 16 ≤ k-q+1 by omega)
  have h2 : t ≤ m := by unfold t; exact_mod_cast (show k-q+1 ≤ m by omega)
  have h3 : (q:ℝ)+3+1 ≤ t := by unfold t; exact_mod_cast (show q+3+1 ≤ k-q+1 by omega)
  have h4 : (q:ℝ)+3 ≤ (m:ℝ)^2 := by
    have : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith
  change t*δ ≤ _ at h
  refine ⟨by nlinarith,?_⟩
  have h5 := mul_le_mul_of_nonneg_right h4 he.le
  have h6 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (m:ℝ)*pairEta m by positivity)
  have h7 := mul_le_mul_of_nonneg_left h (show 0 ≤ (q:ℝ)+3 by positivity)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ t by linarith)
  linarith only [h3,h5,h6,h7,heq]

end NearCube
