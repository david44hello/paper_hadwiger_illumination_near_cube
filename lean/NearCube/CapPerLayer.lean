-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CapLevels
public import NearCube.CapHitBound
public import NearCube.CapLarger
public import NearCube.CapHitDecay

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r j : ℕ} {p δ u : ℝ}

namespace CapDesign

variable (C : CapDesign n r p δ)

def atLayer (j : ℕ) : Finset (Sample n) :=
  (Finset.univ.powersetCard (r+j)).filter fun A => sampleSum C.weights A < r+δ

theorem central (h : CapLayer n r p δ u) :
    ((C.atLayer 0).card:ℝ) ≤ 800 * capScale r p δ * n.choose r := by
  have hn := h.hn
  have hh : 4*(C.L.card:ℝ)*r ≤ 800*capScale r p δ * n * (1:ℕ) := by
    push_cast
    linarith only [C.upper,mul_le_mul_of_nonneg_left C.price (Nat.cast_nonneg n)]
  have hp := cap_scale_pos h
  have ht := cap_hit_bound C.L (by omega : r ≤ n) (le_refl 1) (by positivity) hh (C.atLayer 0)
  rw [pow_one] at ht
  apply ht
  intro A ha
  obtain ⟨hA,hx⟩ := Finset.mem_filter.mp ha
  have hc := (Finset.mem_powersetCard.mp hA).2
  have hl : 0 < ((A ∩ C.L).card:ℝ) := by simpa using C.hits h A hc hx
  exact ⟨hc,by exact_mod_cast hl⟩

theorem higher (h : CapLayer n r p δ u) (hj : 1 ≤ j) (hk : r+j ≤ n) :
    ((C.atLayer j).card:ℝ) ≤ (p/2)^j * n.choose r := by
  have hp := h.hp
  have hr := h.hr
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h2 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ht : 0 < C.t := by linarith [C.large]
  have hd := hp.trans_le C.low
  have hb : (r:ℝ)+j ≤ 2*r*j := by nlinarith
  rcases C.branch with he | he
  · have h0 : C.atLayer j = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro A ha
      obtain ⟨hA,hx⟩ := Finset.mem_filter.mp ha
      have hc := (Finset.mem_powersetCard.mp hA).2
      have hl := C.hits h A hc hx
      have hu : ((A ∩ C.L).card:ℝ) ≤ (r:ℝ)+j := by
        exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans hc.le
      rw [he] at hl
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) j)]
    rw [h0,Finset.card_empty,Nat.cast_zero]
    positivity
  let s := ⌈100*(j:ℝ)*C.t⌉₊
  have hs : 100*(j:ℝ)*C.t ≤ s := Nat.le_ceil _
  have hs' : 1 ≤ s := by
    have hh : (0:ℝ) < s := lt_of_lt_of_le (by positivity) hs
    exact_mod_cast hh
  have hx : 4*(C.L.card:ℝ)*(r+j:ℕ) ≤ 16*C.d*n*s := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg C.L.card),
      mul_le_mul_of_nonneg_left C.upper (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_left hs (show 0 ≤ C.d*n by positivity)]
  have hh : ((C.atLayer j).card:ℝ) ≤ (16*C.d)^s*n.choose (r+j) := by
    apply cap_hit_bound C.L hk hs' (by positivity) hx
    intro A ha
    obtain ⟨hA,hlt⟩ := Finset.mem_filter.mp ha
    have hc := (Finset.mem_powersetCard.mp hA).2
    exact ⟨hc,Nat.ceil_le.mpr (C.hits h A hc hlt).le⟩
  have hg := cap_hit_decay hp C.low C.small C.large he hj hs
  have hf := cap_larger hr (by omega : r ≤ n) hp (by linarith [h.size,h.h1]) j
  apply hh.trans
  apply le_of_mul_le_mul_left _ (pow_pos hp j)
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ (16*C.d)^s by positivity),
    mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (n.choose r))]

end CapDesign

end NearCube
