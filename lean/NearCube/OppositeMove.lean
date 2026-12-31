-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OppositeScore

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {f g : Word m → Fin m}

variable {y : Euc m} {E : Fin m → ℝ} {δ ε : ℝ} {S : Finset (Fin m)}

theorem pair_full_value (y : Euc m) (v : Word m) (δ ε : ℝ) (hij : i ≠ j) :
    endpointDist (shortPoint y v {j} (δ+ε) ε i) =
      min (δ+ε+pairBias y v i) (1-(δ+ε+pairBias y v i)) := by
  change endpointDist (y i + (1/2-(δ+ε))*((if v i then -1 else 1)*
    (if i ∈ ({j} : Finset (Fin m)) then ε else 1))) = _
  simp only [Finset.mem_singleton,if_neg hij,mul_one,pairBias,endpointDist]
  cases h : v i
  · rw [min_comm]
    simp only [Bool.false_eq_true,↓reduceIte]
    congr 1 <;> ring
  simp only [↓reduceIte]
  congr 1 <;> ring

theorem pair_full_bound (hy : y ∈ unitCube m) (hb : nearby y b) (hv : v ∈ freeCube b S)
    (hbin : ∀ i ∉ H, y i = 0 ∨ y i = 1) (hs : S ⊆ H)
    (hlo : ∀ i ∈ S, middleError y i ≤ δ)
    (hhi : ∀ i ∈ H, i ∉ S → δ ≤ middleError y i)
    (he : 0 < ε) (he' : ε ≤ 1/64) (hd : 0 ≤ δ) (hd' : δ ≤ 1/8)
    (hij : i ≠ j) :
    let r := endpointDist (shortPoint y v {j} (δ+ε) ε i)
    0 < r ∧ pairScore H S y v δ j i - ε ≤ r := by
  dsimp only
  rw [pair_full_value _ _ _ _ hij,pair_score_off _ _ _ hs hij]
  by_cases hi : i ∈ S
  · have h1 := hlo i hi
    obtain ⟨h2,h3⟩ := bias_bounds y v i
    rw [if_pos hi]
    exact ⟨lt_min (by linarith) (by linarith),le_min (by linarith) (by linarith)⟩
  rw [if_neg hi,bias_near hb (in_free_cube.mp hv i hi)]
  by_cases hh : i ∈ H
  · have h1 := hhi i hh hi
    have h2 : middleError y i ≤ 1/2 := sub_le_self _
      (le_min (hy i).1 (sub_nonneg.mpr (hy i).2))
    rw [if_pos hh]
    exact ⟨lt_min (by linarith) (by linarith),le_min (by linarith) (by linarith)⟩
  have hz : middleError y i = 1/2 := by
    rcases hbin i hh with h|h <;> norm_num [middleError,endpointDist,h]
  rw [if_neg hh,hz]
  exact ⟨lt_min (by linarith) (by linarith),le_min (by linarith) (by linarith)⟩

end NearCube
