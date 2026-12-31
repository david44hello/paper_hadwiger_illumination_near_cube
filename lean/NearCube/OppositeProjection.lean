-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.EdgeChoice

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem opposite_projection (hr : 2/3 ≤ r) (hr' : r < 1)
    (hi : depth w x i ≤ 1+(1-r)^2) (hp : depth (flipAt w i) p i ≤ 0.5)
    (ho : ∀ l, l ≠ i → |x l-p l| ≤ 0.52)
    {f : Coords n} (hf : f i = 1) (hn : offNorm i f ≤ 0.41) :
    0 ≤ signedVertex w i * (form f x - form f p) := by
  have hsign : |signedVertex w i| = 1 := by
    change |(if w i then (1 : ℝ) else -1)| = 1
    split <;> norm_num
  have hs : (1-r)^2 ≤ (1/3 : ℝ)^2 := by
    have h : 1-r ≤ (1/3 : ℝ) := by linarith only [hr]
    rw [sq, sq]
    exact mul_le_mul h h (sub_nonneg.mpr hr'.le) (by norm_num)
  have hgap : (1/3 : ℝ) ≤ signedVertex w i * (x i - p i) := by
    have hop := opposite_depth w p i
    have hp' : depth (flipAt w i) p i ≤ 1/2 := hp.trans (by norm_num)
    simp only [depth, reflectAt] at hi hp' hop
    linarith only [hi, hp', hop, hs]
  have hoff : -(offNorm i f * 0.52) ≤
      ∑ l ∈ Finset.univ.erase i,
        signedVertex w i * (f l * x l - f l * p l) := by
    rw [offNorm, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum ?_
    intro l hl
    have hterm : |signedVertex w i * (f l * x l - f l * p l)| ≤
        |f l| * 0.52 := by
      rw [abs_mul, hsign, one_mul, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (ho l (Finset.mem_erase.mp hl).1) (abs_nonneg _)
    exact (abs_le.mp hterm).1
  have hcost : offNorm i f * 0.52 ≤ signedVertex w i * (x i - p i) := by
    calc
      offNorm i f * 0.52 ≤ 0.41 * 0.52 :=
        mul_le_mul_of_nonneg_right hn (by norm_num)
      _ ≤ (1/3 : ℝ) := by norm_num
      _ ≤ signedVertex w i * (x i - p i) := hgap
  rw [form_apply, form_apply, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hf, one_mul, one_mul]
  simpa only [neg_add_cancel] using add_le_add hoff hcost

end NearCube
