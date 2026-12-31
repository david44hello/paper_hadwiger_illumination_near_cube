-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.Balance

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma cross_coord (b t c x y s : ℝ)
    (hs : (b - t*c)*s = |b - t*c|)
    (hx : |x - 0.75*s| ≤ 0.25)
    (hy : |y - 0.75*s| ≤ 0.25) :
    0.75 * |b - t*c| - 0.25 * (|b| + |t| * |c|) ≤ b*x - t*(c*y) := by
  have hx' := mul_le_mul_of_nonneg_left hx (abs_nonneg b)
  have hy' := mul_le_mul_of_nonneg_left hy (abs_nonneg (t*c))
  rw [← abs_mul] at hx' hy'
  have h₁ := (abs_le.mp hx').1
  have h₂ := (abs_le.mp hy').2
  rw [abs_mul t c] at h₂
  calc
    _ = b*x - t*(c*y) +
        ((-(|b| * 0.25) - b*(x - 0.75*s)) +
          (t*c*(y - 0.75*s) - |t| * |c| * 0.25)) := by
      rw [← hs]
      ring
    _ ≤ _ := add_le_of_nonpos_right
      (add_nonpos (sub_nonpos.mpr h₁) (sub_nonpos.mpr h₂))

private lemma cross_pair {f u : Coords n} {L : ℝ} {s : Word n}
    (hf : f i = 1)
    (hsg : ∀ l, (u l - u i*f l)*signedVertex s l = |u l - u i*f l|)
    (hgap : |u i| * L ≤ u i * (y i - z i))
    (hclose : ∀ l, l ≠ i → |y l - 0.75*signedVertex s l| ≤ 0.25 ∧
                            |z l - 0.75*signedVertex s l| ≤ 0.25) :
    |u i| * L + 0.75 * offNorm i (fun l => u l-u i*f l) -
      0.25*(offNorm i u+|u i| * offNorm i f) ≤
      form u y - u i * form f z := by
  have hoff :
      0.75 * offNorm i (fun l => u l-u i*f l) -
        0.25*(offNorm i u+|u i| * offNorm i f) ≤
        ∑ l ∈ Finset.univ.erase i, (u l*y l - u i*(f l*z l)) := by
    simp only [offNorm, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro l hl
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    exact cross_coord (u l) (u i) (f l) (y l) (z l) (signedVertex s l)
      (hsg l) (hclose l hli).1 (hclose l hli).2
  have hsplit :
      form u y - u i * form f z =
        u i * (y i - z i) +
          ∑ l ∈ Finset.univ.erase i, (u l*y l - u i*(f l*z l)) := by
    rw [form_apply, form_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [hf, one_mul, mul_sub]
  rw [hsplit, add_sub_assoc]
  exact add_le_add hgap hoff

theorem cross_single {f u : Coords n} (hf : f i = 1) {L a d : ℝ}
    (hp : p ∈ K) (hs : ∀ y ∈ K, form u y ≤ form u p)
    (hupper : ∀ y ∈ K, form f y ≤ d) (hlower : ∀ y ∈ K, a ≤ form f y)
    (points : ∀ s : Word n, ∃ y ∈ K, ∃ z ∈ K, L ≤ y i - z i ∧
        ∀ l, l ≠ i → |y l - 0.75*signedVertex s l| ≤ 0.25 ∧
                        |z l - 0.75*signedVertex s l| ≤ 0.25) :
    |u i| * L + 0.75 * offNorm i (fun l => u l-u i*f l) -
      0.25*(offNorm i u+|u i| * offNorm i f) ≤
      form u p + max (u i) 0 * (-a) + max (-u i) 0 * d := by
  let s : Word n := fun l => if 0 ≤ u l - u i*f l then true else false
  have hsg : ∀ l, (u l - u i*f l)*signedVertex s l = |u l - u i*f l| := by
    intro l
    change (u l - u i*f l) * (if s l then (1 : ℝ) else -1) =
      |u l - u i*f l|
    by_cases h : 0 ≤ u l - u i*f l
    · have he : s l = true := if_pos h
      simp [he, abs_of_nonneg h]
    · have he : s l = false := if_neg h
      simp [he, abs_of_neg (lt_of_not_ge h)]
  obtain ⟨y, hy, z, hz, hL, hclose⟩ := points s
  rcases le_total 0 (u i) with h | h
  · have hgap : |u i| * L ≤ u i * (y i - z i) := by
      rw [abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_left hL h
    refine (cross_pair (y := y) (z := z) hf hsg hgap hclose).trans ?_
    rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_mul, add_zero,
      mul_neg, ← sub_eq_add_neg]
    exact sub_le_sub (hs y hy) (mul_le_mul_of_nonneg_left (hlower z hz) h)
  · have hgap : |u i| * L ≤ u i * (z i - y i) := by
      calc
        |u i| * L ≤ |u i| * (y i - z i) :=
          mul_le_mul_of_nonneg_left hL (abs_nonneg _)
        _ = u i * (z i - y i) := by
          rw [abs_of_nonpos h]
          ring
    refine (cross_pair (y := z) (z := y) hf hsg hgap
      (fun l hl => ⟨(hclose l hl).2, (hclose l hl).1⟩)).trans ?_
    rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_mul, add_zero,
      neg_mul, ← sub_eq_add_neg]
    exact sub_le_sub (hs z hz) (mul_le_mul_of_nonpos_left (hupper y hy) h)

end NearCube
