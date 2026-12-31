-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortPoint

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

theorem short_move (hy : y ∈ unitCube m) (hb : nearby y b) (he : 0 < η) (he' : η < 1/2)
    (hi : v i = b i) (ha : i ∉ A) :
    1/2 - endpointDist (y i) - η ≤ endpointDist (shortPoint y v A η δ i) := by
  have h := hb i
  obtain ⟨h0,h1⟩ := hy i
  change _ ≤ endpointDist (y i + (1/2-η)*((if v i then -1 else 1)*(if i ∈ A then δ else 1)))
  rw [hi,if_neg ha]
  cases hv : b i
  · simp [hv,abs_le,cubeCorner] at h
    simp only [hv,endpointDist]
    rw [min_eq_left (by linarith : y i ≤ 1-y i)]
    apply le_min <;> norm_num <;> linarith
  simp [hv,abs_le,cubeCorner] at h
  simp only [hv,endpointDist]
  rw [min_eq_right (by linarith : 1-y i ≤ y i)]
  apply le_min <;> norm_num <;> linarith

theorem short_still (he : 0 < η) (he' : η < 1/2) (ha : i ∈ A) :
    endpointDist (y i) - η/2 ≤ endpointDist (shortPoint y v A η η i) := by
  have ht : 0 < (1/2-η)*η := mul_pos (by linarith) he
  have hu : (1/2-η)*η < η/2 := by nlinarith
  change _ ≤ endpointDist (y i + (1/2-η)*((if v i then -1 else 1)*(if i ∈ A then η else 1)))
  have h0 : endpointDist (y i) ≤ y i := min_le_left _ _
  have h1 : endpointDist (y i) ≤ 1-y i := min_le_right _ _
  cases hv : v i <;> simp only [if_pos ha,hv,Bool.false_eq_true,↓reduceIte,neg_mul,one_mul,
    mul_neg] <;> apply le_min <;> linarith

theorem short_inside (hy : y ∈ unitCube m) (hb : nearby y b) (he : 0 < η)
    (he' : η < 1/2) (hv : v ∈ freeCube b (A ∩ activeCoords y η)) :
    ∀ i, shortPoint y v A η η i ∈ Set.Ioo (0:ℝ) 1 := by
  intro i
  by_cases hi : i ∈ A ∩ activeCoords y η
  · obtain ⟨ha,hh⟩ := Finset.mem_inter.mp hi
    have h1 := (Finset.mem_filter.mp hh).2
    have h2 := short_still (v := v) (y := y) he he' ha
    have h3 := le_min_iff.mp h2
    exact ⟨by linarith [h3.1],by linarith [h3.2]⟩
  exact short_nearest hy hb he he' he (by linarith) (in_free_cube.mp hv i hi)

end NearCube
