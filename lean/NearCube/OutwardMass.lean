-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.SupportCoords

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem outside_positive (pl : placed K z r) (hr : 2/3 ≤ r)
    (hx : x ∈ K) (hdep : ∀ l, l ≠ i → depth w x l ≤ 0.52)
    (u : Coords n) (hne : u ≠ 0) (hz : u i = 0)
    (hs : ∀ y ∈ K, ∑ l, (depth w x l - depth w y l)*u l ≤ 0) :
    0 < ∑ l, depth w z l * u l := by
  have hr0 : 0 ≤ r := le_trans (by norm_num : (0 : ℝ) ≤ 2/3) hr
  have hr' : (0.52 : ℝ) < r :=
    lt_of_lt_of_le (by norm_num : (0.52 : ℝ) < 2/3) hr
  have hpos : 0 < ∑ l, |u l| := by
    obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    exact Finset.sum_pos' (fun l _ => abs_nonneg (u l))
      ⟨k, Finset.mem_univ k, abs_pos.mpr hk⟩
  have hbound : -(0.52 : ℝ) * (∑ l, |u l|) ≤ ∑ l, depth w x l * u l := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    by_cases hli : l = i
    · subst l
      simp [hz]
    · have hd := (depth_in_cube pl.2.2.1 hx w l).1
      calc
        -(0.52 : ℝ) * |u l| = -(0.52 * |u l|) := neg_mul _ _
        _ ≤ -(depth w x l * |u l|) :=
          neg_le_neg (mul_le_mul_of_nonneg_right (hdep l hli) (abs_nonneg _))
        _ = depth w x l * (-|u l|) := (mul_neg _ _).symm
        _ ≤ depth w x l * u l :=
          mul_le_mul_of_nonneg_left (neg_abs_le _) hd
  have hbox := support_box pl.2.1 hr0 hs
  simp only [sub_mul, Finset.sum_sub_distrib] at hbox
  have hstrict := mul_lt_mul_of_pos_right hr' hpos
  linarith only [hbox, hbound, hstrict]

end NearCube
