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

private lemma cross_upper_mul (t : ℝ) {a d s : ℝ} (hs : a ≤ s ∧ s ≤ d) :
    t * s ≤ max t 0 * d - max (-t) 0 * a := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left hs.2 ht
  · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_mul,
      zero_sub, neg_mul, neg_neg]
    exact mul_le_mul_of_nonpos_left hs.1 ht

private lemma cross_upper_split (v f : Coords n) (i : Fin n) (x : Euc n) :
    form v x = v i * form f x + form (fun l => v l - v i * f l) x := by
  rw [form_apply, form_apply, form_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro l _
  ring

private lemma cross_upper_off (u : Coords n) {c : Euc n} (hu : u i = 0)
    (ho : ∀ l, l ≠ i → |x l - c l| ≤ 0.26) :
    form u x ≤ form u c + 0.26 * offNorm i u := by
  have he := Finset.sum_erase_add Finset.univ
    (fun l => u l * (x l - c l)) (Finset.mem_univ i)
  simp only [hu, zero_mul, add_zero] at he
  rw [add_comm (form u c), ← sub_le_iff_le_add, form_apply, form_apply,
    ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  rw [← he, offNorm, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro l hl
  calc
    u l * (x l - c l) ≤ |u l * (x l - c l)| := le_abs_self _
    _ = |u l| * |x l - c l| := abs_mul _ _
    _ ≤ |u l| * 0.26 :=
      mul_le_mul_of_nonneg_left (ho l (Finset.mem_erase.mp hl).1) (abs_nonneg _)
    _ = 0.26 * |u l| := mul_comm _ _

theorem cross_upper {X : Set (Euc n)} (b : Balance K X i)
    {f : Coords n} (hf : f i = 1) {c : Euc n} {a d : ℝ}
    (h : ∀ x ∈ X, a ≤ form f x ∧ form f x ≤ d)
    (ho : ∀ x ∈ X, ∀ l, l ≠ i → |x l-c l| ≤ 0.26) :
    b.cost ≤ d-a+0.26*b.residue f := by
  let u : Fin b.size → Coords n := fun j l => b.cov j l - b.cov j i * f l
  have hui (j : Fin b.size) : u j i = 0 := by
    simp only [u, hf, mul_one, sub_self]
  have hzero (l : Fin n) : ∑ j, u j l = 0 := by
    simp only [u, Finset.sum_sub_distrib, ← Finset.sum_mul, b.zero_sum,
      zero_mul, sub_zero]
  have hc : ∑ j, form (u j) c = 0 := by
    simp only [form_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero ?_
    intro l _
    rw [← Finset.sum_mul, hzero, zero_mul]
  have hres : (∑ j, offNorm i (u j)) = b.residue f := rfl
  calc
    b.cost ≤ ∑ j, ((max (b.cov j i) 0 * d - max (-b.cov j i) 0 * a) +
        (form (u j) c + 0.26 * offNorm i (u j))) := by
      unfold Balance.cost
      refine Finset.sum_le_sum ?_
      intro j _
      rw [cross_upper_split (b.cov j) f i (b.pts j)]
      exact add_le_add
        (cross_upper_mul (b.cov j i) (h _ (b.mem j)))
        (cross_upper_off (u j) (hui j) (ho _ (b.mem j)))
    _ = d-a+0.26*b.residue f := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, b.positive, b.negative,
        Finset.sum_add_distrib, hc, ← Finset.mul_sum, hres,
        one_mul, one_mul, zero_add]

end NearCube
