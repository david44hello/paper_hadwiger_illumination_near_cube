-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingShort

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

variable {t ε γ ρ : ℝ} {F Z : Set (Euc m)}

theorem blend_core (hy : y ∈ unitCube m) (hz : z ∈ unitCube m) (hb : nearby y b)
    (he : 0 < η) (he' : η ≤ 1/8) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hgap : ∀ i, v i ≠ b i → i ∈ A ∧ δ ≤ η*|z i-cubeCorner b i|)
    (h : (k:ℝ) + 2*m*η < freeDepth y A + A.card*(δ/4)) :
    shortPoint (blendPoint y z η) v A η δ ∈ kernelRegion m k := by
  let c := shortPoint (blendPoint y z η) v A η δ
  have hs (i) (hi : i ∈ A) := blend_short hy hz hb he he' hd hd'
    (fun hh => (hgap i hh).2) hi
  have hn (i) (hi : i ∈ Aᶜ) := blend_full (δ := δ) hy hz hb he he'
    (show v i = b i from Classical.byContradiction fun hne => Finset.mem_compl.mp hi (hgap i hne).1)
    (Finset.mem_compl.mp hi)
  constructor
  · intro i
    by_cases hi : i ∈ A
    · exact (hs i hi).1
    exact (hn i (Finset.mem_compl.mpr hi)).1
  have h1 := Finset.sum_le_sum fun i (hi : i ∈ A) => (hs i hi).2
  have h2 := Finset.sum_le_sum fun i (hi : i ∈ Aᶜ) => (hn i hi).2
  rw [Finset.sum_const,nsmul_eq_mul] at h1
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h2
  have h3 : (Aᶜ.card:ℝ) ≤ m := by exact_mod_cast (by simpa using Finset.card_le_univ Aᶜ : Aᶜ.card ≤ m)
  rw [← Finset.sum_add_sum_compl A]
  unfold freeDepth at h
  linarith only [h1,h2,h,mul_le_mul_of_nonneg_right h3 he.le]

theorem blend_lit (hk : 1 ≤ k) (hm : 2*k < m) (hF : F ∈ faceFamily m k)
    (hz : z ∈ F) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hx : x ∈ F) (hy : y ∈ unitCube m)
    (hz' : z = t • x + (1-t) • y) (hb : nearby y b)
    (he : 0 < η) (he' : η ≤ 1/8) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hgap : ∀ i, v i ≠ b i → i ∈ A ∧ δ ≤ η*|z i-cubeCorner b i|)
    (h : (k:ℝ) + 2*m*η < freeDepth y A + A.card*(δ/4)) :
    Illuminates F (light v A δ) z := by
  obtain ⟨t',h1,h2,h3⟩ := blend_again ht ht' he.le (by linarith) hz'
  exact short_reaches hk hm hF h1 h2 hx h3 (by linarith : 0 < 1/2-η)
    (light_ne (by omega) hd _ _) (blend_core hy (hF.2.2.1 hz) hb he he' hd hd' hgap h)

end NearCube
