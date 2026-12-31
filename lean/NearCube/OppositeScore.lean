-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OppositeBias

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {f g : Word m → Fin m}

variable {y : Euc m} {E : Fin m → ℝ} {δ ε : ℝ} {S : Finset (Fin m)}

def pairScore (H S : Finset (Fin m)) (y : Euc m) (v : Word m) (δ : ℝ) (j i : Fin m) :=
  1/2 - δ + (if i ∈ H then 3*δ - 1/2 else 0) +
    (if i ∈ S then pairBias y v i - δ else 0) + (if i = j then 1/2-3*δ else 0)

theorem pair_score_sum (hH : H.card = k) (hm : m = 3*k) (hc : S.card = q)
    (hb : 0 ≤ ∑ i ∈ S, pairBias y v i) (j : Fin m) :
    (k:ℝ) + 1/2 - (q+3:ℝ)*δ ≤ ∑ i, pairScore H S y v δ j i := by
  have hm' : (m:ℝ) = 3*k := by exact_mod_cast hm
  simp only [pairScore,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ↓reduceIte, ← Finset.sum_filter, Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    hH,hc,hm']
  linarith

theorem pair_score_off (y : Euc m) (v : Word m) (δ : ℝ) (hs : S ⊆ H)
    (hij : i ≠ j) :
    pairScore H S y v δ j i =
      if i ∈ S then δ + pairBias y v i
      else if i ∈ H then 2*δ else 1/2-δ := by
  by_cases h : i ∈ S
  · simp [pairScore,h,hs h,hij]; ring
  by_cases h' : i ∈ H <;> simp [pairScore,h,h',hij] <;> ring

end NearCube
