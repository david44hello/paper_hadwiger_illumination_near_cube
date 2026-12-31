-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ClipBounds
public import NearCube.MeshFair

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem clip_entry {y v : Mesh N} {b : ℝ} (hN : 0 < N) (hr : 0 < r) (hu : r ≤ 1/2)
    (hb : b ∈ Icc (0:ℝ) 1) (hs : b ≤ r/4 ∨ b ≤ meshLevel y)
    (hf : 1-r < b → meshLevel y = 1) (hv : fairAllows y v) :
    |meshSign y.1 * b - (1-r)*clipValue r v| ≤ 1-r^2/2 := by
  have hc := cell_level_mem hN v
  let q := max r (cellLevel v)
  have hq : r ≤ q := le_max_left _ _
  have hl : q ≤ 1 := max_le (by linarith) hc.2
  have h1 : 0 ≤ (1-r)*q := mul_nonneg (by linarith) (hr.le.trans hq)
  have h2 : (1-r)*q ≤ 1-r := mul_le_of_le_one_right (by linarith) hl
  obtain ⟨hb0,hb1⟩ := hb
  change |meshSign y.1 * b - (1-r)*(meshSign v.1 * q)| ≤ _
  rw [mul_left_comm (1-r)]
  by_cases h : y.1 = v.1
  · rw [h,← mul_sub,abs_mul,mesh_sign_abs,one_mul,abs_le]
    have h3 := mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ 1-r)
    constructor <;> nlinarith
  have he : meshSign v.1 = -meshSign y.1 := by
    cases h1 : y.1 <;> cases h2 : v.1 <;> simp [meshSign,h1,h2] at h ⊢
  rw [he,neg_mul,sub_neg_eq_add,← mul_add,abs_mul,mesh_sign_abs,one_mul,
    abs_of_nonneg (add_nonneg hb0 h1)]
  rcases hs with hs|hs
  · nlinarith
  have hm := fair_error hN hv
  rw [cell_opp h] at hm
  have hx : b ≤ 1-r := by
    by_contra! hh
    linarith [hf hh,hc.1]
  have hq' : q ≤ 1-b := max_le (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hq' (by linarith : 0 ≤ 1-r)]

end NearCube
