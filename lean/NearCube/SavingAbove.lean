-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingSlack
public import NearCube.SavingFallback

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

variable {t ε γ ρ : ℝ} {F Z : Set (Euc m)}

theorem saves_above (hk : 1 ≤ k) (hm : 3*k < m) (hD : fewNeighbors k D) :
    saves k D := by
  intro Z hc hmiss
  obtain ⟨ρ,hρ,hρ',hsep⟩ := savings_gap hc hmiss
  obtain ⟨η,he,he',heq⟩ := choose_margin m (by norm_num : (0:ℝ) < 1/4)
  let δ := η * min ρ (1/8)
  have hd : 0 < δ := mul_pos he (lt_min hρ (by norm_num))
  have hd' : δ ≤ 1/2 := by
    have := mul_le_mul_of_nonneg_left (min_le_left ρ (1/8)) he.le
    unfold δ
    nlinarith
  refine ⟨fun w => light w (flipsInto w D) δ,fun w _ => light_ne (by omega) hd w _,?_⟩
  intro F hF z hz H t x y hH ht ht' hx hy hz' hbin b hb huse
  by_cases hv : b ∈ D
  case neg =>
    exact ⟨b,hv,lit_retained hk (by omega) hF hz ht ht' hx hy hz' hb hd hd'
      (depth_above hm hy hH hbin (hD.2 b hv) hd)⟩
  obtain ⟨i,hi,hmid⟩ : ∃ i, min ρ (1/8) ≤ |z i - cubeCorner b i| ∧
      ((∀ j, endpointDist (y j) ≤ 1/4) ∨ 1/4 ≤ endpointDist (y i)) := by
    by_cases h : ∀ j, endpointDist (y j) ≤ 1/4
    · obtain ⟨i,hi⟩ := hsep z (huse.resolve_left (not_not.mpr hv)) b hv
      exact ⟨i,(min_le_left _ _).trans hi,Or.inl h⟩
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact ⟨i,(min_le_right _ _).trans (gap_from_middle ht ht' (hF.2.2.1 hx) hz' hi.le b),
      Or.inr hi.le⟩
  have hw := independent_flip hD.1 hv i
  have hmem : i ∈ flipsInto (flipAt b i) D :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [flip_twice]; exact hv⟩
  have hslack := depth_neighbor hk hm hy hH hbin (hD.2 _ hw)
    (hmid.imp_right (fun hi => ⟨i,hmem,hi⟩))
  exact ⟨_,hw,lit_neighbor hk (by omega) hF hz ht ht' hx hy hz' hb he he' hd hd'
    (mul_le_mul_of_nonneg_left hi he.le) hv (by linarith)⟩

end NearCube
