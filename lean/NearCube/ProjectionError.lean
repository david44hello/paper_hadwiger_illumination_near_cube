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

private lemma motion_projection_aux {H B : ℝ}
    (hi : H = signedVertex w i * (p i - x i))
    {f : Coords n} (hf : f i = 1) (hn : offNorm i f ≤ 0.41)
    (hB : 0 ≤ B) (hm : ∀ l, l ≠ i → |x l - p l| ≤ B) :
    signedVertex w i * (form f x - form f p) ≤ 0.41 * B - H := by
  have hs : |signedVertex w i| = 1 := by
    change |(if w i then (1 : ℝ) else -1)| = 1
    split <;> simp
  let g : Fin n → ℝ := fun l => signedVertex w i * (f l * x l - f l * p l)
  have hgi : g i = -H := by
    dsimp only [g]
    rw [hf, hi]
    ring
  have hrest : (∑ l ∈ Finset.univ.erase i, g l) ≤ 0.41 * B := by
    calc
      _ ≤ ∑ l ∈ Finset.univ.erase i, |f l| * B := by
        refine Finset.sum_le_sum ?_
        intro l hl
        refine (le_abs_self (g l)).trans ?_
        dsimp only [g]
        rw [← mul_sub, abs_mul, hs, one_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hm l (Finset.mem_erase.mp hl).1) (abs_nonneg _)
      _ = offNorm i f * B := by rw [offNorm, Finset.sum_mul]
      _ ≤ 0.41 * B := mul_le_mul_of_nonneg_right hn hB
  calc
    _ = ∑ l, g l := by
      rw [form_apply, form_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (∑ l ∈ Finset.univ.erase i, g l) + g i :=
      (Finset.sum_erase_add _ g (Finset.mem_univ i)).symm
    _ ≤ 0.41 * B - H := by
      rw [sub_eq_add_neg]
      exact add_le_add hrest hgi.le

theorem motion_projection {d H h : ℝ}
    (hr : 2/3 ≤ r) (hr' : r < 1) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (ha : d ≤ A) (hh : 0 ≤ h)
    (hin : 0 ≤ H → ∀ l, l ≠ i → |x l - p l| ≤ H / min (r+d) (r-d+A) * r)
    (hout : H < 0 → A ≤ 0.101 ∧ -H ≤ h ∧
      ∀ l, l ≠ i → |x l - p l| ≤ -H / (r+d-A) * r)
    (hi : H = signedVertex w i * (p i - x i))
    {f : Coords n} (hf : f i = 1) (hn : offNorm i f ≤ 0.41) :
    signedVertex w i * (form f x - form f p) ≤ 1.5*h := by
  have hr0 : 0 < r := by linarith
  rcases le_or_gt 0 H with hH | hH
  · have hmin : r ≤ min (r+d) (r-d+A) := by
      exact le_min (by linarith) (by linarith)
    have hden : 0 < min (r+d) (r-d+A) := lt_of_lt_of_le hr0 hmin
    have hratio : H / min (r+d) (r-d+A) * r ≤ H := by
      calc
        _ ≤ H / min (r+d) (r-d+A) * min (r+d) (r-d+A) :=
          mul_le_mul_of_nonneg_left hmin (div_nonneg hH hden.le)
        _ = H := div_mul_cancel₀ _ hden.ne'
    have hproj := motion_projection_aux hi hf hn hH
      (fun l hl => (hin hH l hl).trans hratio)
    linarith only [hproj, hH, hh]
  · obtain ⟨hA, hHh, hmove⟩ := hout hH
    have hden : 0 < r+d-A := by linarith
    have hneg : 0 ≤ -H := by linarith
    have hdiv : 0 ≤ -H / (r+d-A) := div_nonneg hneg hden.le
    have hcoeff : 0.41 * r ≤ 0.5 * (r+d-A) := by linarith
    have herr : 0.41 * (-H / (r+d-A) * r) ≤ 0.5 * (-H) := by
      calc
        _ = (-H / (r+d-A)) * (0.41 * r) := by ring
        _ ≤ (-H / (r+d-A)) * (0.5 * (r+d-A)) :=
          mul_le_mul_of_nonneg_left hcoeff hdiv
        _ = 0.5 * ((-H / (r+d-A)) * (r+d-A)) := by ring
        _ = 0.5 * (-H) := by rw [div_mul_cancel₀ _ hden.ne']
    have hproj := motion_projection_aux hi hf hn (mul_nonneg hdiv hr0.le) hmove
    linarith only [hproj, herr, hHh]

end NearCube
