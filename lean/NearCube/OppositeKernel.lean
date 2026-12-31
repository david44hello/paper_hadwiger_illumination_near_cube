-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OppositeMove

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {f g : Word m → Fin m}

variable {y : Euc m} {E : Fin m → ℝ} {δ ε : ℝ} {S : Finset (Fin m)}

theorem pair_short_bound (v : Word m) (hs : S ⊆ H) (hj : j ∈ S)
    (hlo : ∀ i ∈ S, middleError y i ≤ δ)
    (he : 0 < ε) (he' : ε ≤ 1/64) (hd : 0 ≤ δ) (hd' : δ ≤ 1/8) :
    let r := endpointDist (shortPoint y v {j} (δ+ε) ε j)
    0 < r ∧ pairScore H S y v δ j j - ε ≤ r := by
  dsimp only
  have h1 := hlo j hj
  have h2 : pairBias y v j ≤ δ := (bias_bounds y v j).2.trans h1
  have h3 : 1/2 - δ ≤ endpointDist (y j) := by unfold middleError at h1; linarith
  have h4 := le_min_iff.mp h3
  have h5 : 0 ≤ (1/2-(δ+ε))*ε := mul_nonneg (by linarith) he.le
  have h6 : (1/2-(δ+ε))*ε ≤ ε/2 := by nlinarith
  have r : 1/2-δ-ε/2 ≤ endpointDist (shortPoint y v {j} (δ+ε) ε j) := by
    change _ ≤ endpointDist (y j + (1/2-(δ+ε))*((if v j then -1 else 1)*
      (if j ∈ ({j} : Finset (Fin m)) then ε else 1)))
    simp only [Finset.mem_singleton,↓reduceIte,endpointDist]
    split <;> apply le_min <;> linarith [h4.1,h4.2]
  simp only [pairScore,if_pos hj,if_pos (hs hj),↓reduceIte]
  exact ⟨by linarith,by linarith⟩

theorem pair_kernel (hy : y ∈ unitCube m) (hb : nearby y b) (hv : v ∈ freeCube b S)
    (hbin : ∀ i ∉ H, y i = 0 ∨ y i = 1) (hs : S ⊆ H) (hj : j ∈ S)
    (hlo : ∀ i ∈ S, middleError y i ≤ δ)
    (hhi : ∀ i ∈ H, i ∉ S → δ ≤ middleError y i)
    (he : 0 < ε) (he' : ε ≤ 1/64) (hd : 0 ≤ δ) (hd' : δ ≤ 1/8)
    (hm : m = 3*k) (hH : H.card = k) (hc : S.card = q)
    (hpos : 0 ≤ ∑ i ∈ S, pairBias y v i)
    (hmargin : (q+3:ℝ)*δ + m*ε < 1/2) :
    shortPoint y v {j} (δ+ε) ε ∈ kernelRegion m k := by
  let c := shortPoint y v {j} (δ+ε) ε
  have hi (i) : 0 < endpointDist (c i) ∧
      pairScore H S y v δ j i - ε ≤ endpointDist (c i) := by
    by_cases h : i = j
    · subst i
      exact pair_short_bound v hs hj hlo he he' hd hd'
    exact pair_full_bound hy hb hv hbin hs hlo hhi he he' hd hd' h
  constructor
  · intro i
    exact ⟨(lt_min_iff.mp (hi i).1).1,sub_pos.mp (lt_min_iff.mp (hi i).1).2⟩
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hi i).2
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
  exact lt_of_lt_of_le (by linarith [pair_score_sum (δ := δ) hH hm hc hpos j]) h1

end NearCube
