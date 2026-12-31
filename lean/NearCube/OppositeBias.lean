-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OppositeOrder
public import NearCube.OppositeChoice

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {f g : Word m → Fin m}

variable {y : Euc m} {E : Fin m → ℝ} {δ ε : ℝ} {S : Finset (Fin m)}

def pairBias (y : Euc m) (v : Word m) (i : Fin m) :=
  if v i then y i - 1/2 else 1/2 - y i

theorem bias_bounds (y : Euc m) (v : Word m) (i : Fin m) :
    -middleError y i ≤ pairBias y v i ∧ pairBias y v i ≤ middleError y i := by
  have h1 : endpointDist (y i) ≤ y i := min_le_left _ _
  have h2 : endpointDist (y i) ≤ 1-y i := min_le_right _ _
  unfold pairBias middleError
  split <;> constructor <;> linarith

theorem bias_near (hb : nearby y b) (hi : v i = b i) :
    pairBias y v i = middleError y i := by
  have h := hb i
  rw [pairBias,hi,middleError,endpointDist]
  cases hh : b i <;> simp [hh,cubeCorner,abs_le] at h ⊢
  · linarith [h.2]
  rw [min_eq_right (by linarith)]
  ring

theorem opposite_bias (y : Euc m) (v : Word m) (S : Finset (Fin m)) :
    (∑ i ∈ S, pairBias y (opposite S v) i) = -∑ i ∈ S, pairBias y v i := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [pairBias,opposite_switch hi]
  cases v i <;> simp <;> ring

theorem pair_preferred (hh : pairHit b S D f) (y : Euc m) :
    ∃ v ∈ freeWords (freeCube b S) D, f v ∈ S ∧ 0 ≤ ∑ i ∈ S, pairBias y v i := by
  obtain ⟨v,hv,h1,h2⟩ := hh
  obtain ⟨hw,hu⟩ := mem_pair_set.mp hv
  rcases le_total 0 (∑ i ∈ S, pairBias y v i) with ht|ht
  · exact ⟨v,hw,h1,ht⟩
  exact ⟨_,hu,h2,by rw [opposite_bias]; exact neg_nonneg.mpr ht⟩

end NearCube
