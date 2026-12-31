-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingDepth
public import NearCube.SavingGap

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

variable {t ε γ ρ : ℝ} {F Z : Set (Euc m)}

theorem lit_retained (hk : 1 ≤ k) (hm : 2*k < m) (hF : F ∈ faceFamily m k)
    (hz : z ∈ F) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hx : x ∈ F) (hy : y ∈ unitCube m)
    (hz' : z = t • x + (1-t) • y) (hb : nearby y b) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (h : (k:ℝ) < freeDepth y A + A.card*(δ/4)) :
    Illuminates F (light b A δ) z := by
  obtain ⟨η,h1,h2,h3⟩ := choose_margin m (sub_pos.mpr h)
  exact blend_lit hk hm hF hz ht ht' hx hy hz' hb h1 h2 hd hd'
    (fun i hi => (hi rfl).elim) (by linarith)

theorem lit_neighbor (hk : 1 ≤ k) (hm : 2*k < m) (hF : F ∈ faceFamily m k)
    (hz : z ∈ F) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hx : x ∈ F) (hy : y ∈ unitCube m)
    (hz' : z = t • x + (1-t) • y) (hb : nearby y b)
    (he : 0 < η) (he' : η ≤ 1/8) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hi : δ ≤ η*|z i-cubeCorner b i|) (hv : b ∈ D)
    (h : (k:ℝ) + 2*m*η < freeDepth y (flipsInto (flipAt b i) D)) :
    Illuminates F (light (flipAt b i) (flipsInto (flipAt b i) D) δ) z := by
  refine blend_lit hk hm hF hz ht ht' hx hy hz' hb he he' hd hd' ?_
    (h.trans_le (le_add_of_nonneg_right (by positivity)))
  intro j hj
  have heq : j = i := by by_contra hn; exact hj (by simp [flipAt,hn])
  subst j
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [flip_twice]; exact hv⟩,hi⟩

theorem gap_from_middle (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hx : x ∈ unitCube m) (hz' : z = t • x + (1-t) • y)
    (hi : 1/4 ≤ endpointDist (y i)) (b : Word m) :
    1/8 ≤ |z i-cubeCorner b i| := by
  have he : z i = t*x i + (1-t)*y i := by rw [hz']; rfl
  obtain ⟨ha,hb⟩ := le_min_iff.mp hi
  have h0 := mul_nonneg ht (hx i).1
  have h1 := mul_le_mul_of_nonneg_left (hx i).2 ht
  have h2 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-t by linarith)
  have h3 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-t by linarith)
  rw [le_abs]
  cases h : b i <;> simp [cubeCorner,h] <;> first | left; linarith | right; linarith

end NearCube
