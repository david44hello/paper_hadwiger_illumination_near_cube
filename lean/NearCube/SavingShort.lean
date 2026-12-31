-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingPoint

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

variable {t ε γ ρ : ℝ} {F Z : Set (Euc m)}

theorem blend_short (hy : y ∈ unitCube m) (hz : z ∈ unitCube m) (hb : nearby y b)
    (he : 0 < η) (he' : η ≤ 1/8) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hgap : v i ≠ b i → δ ≤ η*|z i-cubeCorner b i|) (ha : i ∈ A) :
    let c := shortPoint (blendPoint y z η) v A η δ i
    c ∈ Set.Ioo (0:ℝ) 1 ∧ δ/4 ≤ endpointDist c := by
  obtain ⟨hl,hu,h1,h2,h3,h4⟩ := blend_bounds hy hz he he' i
  obtain ⟨hz0,hz1⟩ := hz i
  have hhi := hb i
  have ha1 : δ/4 ≤ (1/2-η)*δ := by nlinarith
  have ha2 : (1/2-η)*δ ≤ δ/2 := by nlinarith
  let c := blendPoint y z η i + (1/2-η)*((if v i then -1 else 1)*(if i ∈ A then δ else 1))
  change c ∈ Set.Ioo (0:ℝ) 1 ∧ δ/4 ≤ endpointDist c
  suffices h : δ/4 ≤ c ∧ δ/4 ≤ 1-c by
    exact ⟨⟨by linarith [h.1],by linarith [h.2]⟩, le_min h.1 h.2⟩
  unfold c
  rw [if_pos ha]
  cases h : b i <;> cases g : v i <;>
    simp [h,g,abs_le,cubeCorner,abs_of_nonneg hz0,abs_of_nonpos (sub_nonpos.mpr hz1)] at hhi hgap ⊢ <;>
    constructor <;> linarith

end NearCube
