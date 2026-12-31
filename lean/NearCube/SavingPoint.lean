-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

variable {t ε γ ρ : ℝ} {F Z : Set (Euc m)}

theorem blend_bounds (hy : y ∈ unitCube m) (hz : z ∈ unitCube m)
    (he : 0 < η) (he' : η ≤ 1/8) (i : Fin m) :
    0 ≤ blendPoint y z η i ∧ blendPoint y z η i ≤ 1 ∧
    y i - η ≤ blendPoint y z η i ∧ blendPoint y z η i ≤ y i + η ∧
    η*z i ≤ blendPoint y z η i ∧ blendPoint y z η i ≤ 1-η*(1-z i) := by
  obtain ⟨h0,h1⟩ := hy i
  obtain ⟨h2,h3⟩ := hz i
  have h4 := mul_nonneg (show 0 ≤ 1-η by linarith) h0
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-η by linarith)
  simp only [blendPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem blend_full (hy : y ∈ unitCube m) (hz : z ∈ unitCube m) (hb : nearby y b)
    (he : 0 < η) (he' : η ≤ 1/8) (hi : v i = b i) (ha : i ∉ A) :
    let c := shortPoint (blendPoint y z η) v A η δ i
    c ∈ Set.Ioo (0:ℝ) 1 ∧ 1/2 - endpointDist (y i) - 2*η ≤ endpointDist c := by
  obtain ⟨hl,hu,h1,h2,h3,h4⟩ := blend_bounds hy hz he he' i
  have hhi := hb i
  have ht : blendPoint y z η i = (1-η)*y i + η*z i := rfl
  have ht' := mul_nonneg he.le (hz i).1
  have ht'' := mul_le_mul_of_nonneg_left (hz i).2 he.le
  let c := blendPoint y z η i + (1/2-η)*((if v i then -1 else 1)*(if i ∈ A then δ else 1))
  change c ∈ Set.Ioo (0:ℝ) 1 ∧ 1/2 - endpointDist (y i) - 2*η ≤ endpointDist c
  unfold c
  rw [hi,if_neg ha]
  cases h : b i
  · simp [h,abs_le,cubeCorner] at hhi
    simp only [h,endpointDist]
    rw [min_eq_left (by linarith : y i ≤ 1-y i)]
    refine ⟨⟨?_,?_⟩, le_min ?_ ?_⟩ <;> norm_num <;> nlinarith
  simp [h,abs_le,cubeCorner] at hhi
  simp only [h,endpointDist]
  rw [min_eq_right (by linarith : 1-y i ≤ y i)]
  refine ⟨⟨?_,?_⟩, le_min ?_ ?_⟩ <;> norm_num <;> nlinarith

end NearCube
