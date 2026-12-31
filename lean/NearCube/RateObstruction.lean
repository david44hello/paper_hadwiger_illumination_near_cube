-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TruncatedBody

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {x d : Euc m} {w v : Word m} {s t : ℝ}

theorem half_test_arithmetic (hm : 5 ≤ m) (ht : 0 < t) :
    (1+t)*(1/4)*(m:ℝ) ≤ (↑(m/2:ℕ):ℝ) * |1-t| + (↑(m-m/2:ℕ):ℝ) * t := by
  have h1 : (5:ℝ) ≤ m := by exact_mod_cast hm
  have h2 : 2 * (↑(m/2:ℕ):ℝ) ≤ m := by exact_mod_cast (show 2*(m/2) ≤ m by omega)
  have h3 : (m:ℝ) ≤ 2 * (↑(m/2:ℕ):ℝ)+1 := by exact_mod_cast (show m ≤ 2*(m/2)+1 by omega)
  rw [Nat.cast_sub (show m/2 ≤ m by omega)]
  rcases le_total t 1 with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ (↑(m/2:ℕ):ℝ) - (m:ℝ)/4 by linarith),
      mul_nonneg ht.le (show 0 ≤ (m:ℝ)-2 * (↑(m/2:ℕ):ℝ) by linarith)]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  nlinarith

def halfTest (H : Finset (Fin m)) : Euc m := WithLp.toLp 2 fun i => if i ∈ H then 1 else 0

theorem test_vertex_bound {H : Finset (Fin m)} (hm : 5 ≤ m) (hh : H.card = m/2)
    (ht : 0 < t) (w : Word m) :
    (1+t)*(1/4)*(m:ℝ) ≤ ∑ i, |halfTest H i - t*signedVertex w i| := by
  let f := fun i => |halfTest H i - t*signedVertex w i|
  change _ ≤ ∑ i, f i
  rw [← Finset.sum_add_sum_compl H f]
  have hl : ∑ _i ∈ H, |1-t| ≤ ∑ i ∈ H, f i := by
    apply Finset.sum_le_sum
    intro i hi
    cases hw : w i
    · simp [f,halfTest,signedVertex,hi,hw]
      rw [abs_le,abs_of_pos (by linarith : 0 < 1+t)]
      constructor <;> linarith
    simp [f,halfTest,signedVertex,hi,hw]
  have hr (i) (h : i ∈ Hᶜ) : f i = t := by
    cases hw : w i <;> simp [f,halfTest,signedVertex,Finset.mem_compl.mp h,hw,abs_of_pos ht]
  rw [Finset.sum_congr rfl hr,Finset.sum_const,Finset.card_compl,Fintype.card_fin,hh,nsmul_eq_mul]
  rw [Finset.sum_const,hh,nsmul_eq_mul] at hl
  exact (half_test_arithmetic hm ht).trans (add_le_add hl (le_refl _))

theorem two_steps_forbidden {H : Finset (Fin m)} (hm : 5 ≤ m) (hh : H.card = m/2)
    (h : Illuminates (truncated m (1/4)) d (signedVertex w))
    (h' : Illuminates (truncated m (1/4)) d (halfTest H)) : False := by
  obtain ⟨_,s,hs,hs'⟩ := h
  obtain ⟨_,r,hr,hr'⟩ := h'
  let t := r/s
  have ht : 0 < t := by unfold t; positivity
  have he : r = t*s := (div_mul_cancel₀ _ hs.ne').symm
  have h1 := (trunc_strict (by omega) (by norm_num) hs').2
  have h2 := (trunc_strict (by omega) (by norm_num) hr').2
  have hu (i) : |halfTest H i - t*signedVertex w i| ≤
      |(halfTest H + r • d) i| + t * |(signedVertex w + s • d) i| := by
    change _ ≤ |halfTest H i + r*d i| + t * |signedVertex w i + s*d i|
    rw [← abs_of_pos ht,← abs_mul]
    rw [abs_of_pos ht,show halfTest H i - t*signedVertex w i =
      halfTest H i + r*d i - t*(signedVertex w i+s*d i) by rw [he]; ring]
    exact abs_sub _ _
  have hl := (test_vertex_bound hm hh ht w).trans
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hu i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hl
  linarith [mul_lt_mul_of_pos_left h1 ht]

end NearCube
