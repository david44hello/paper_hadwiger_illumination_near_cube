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

private lemma sum_at_coord (i : Fin n) (f : Fin n → ℝ) :
    (∑ l, f l) = f i + ∑ l ∈ Finset.univ.erase i, f l := by
  rw [add_comm]
  exact (Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)).symm

private lemma balance_translation_zero {X : Set (Euc n)} (b : Balance K X i)
    (c : Euc n) (s : Finset (Fin n)) :
    (∑ j, ∑ l ∈ s, b.cov j l * c l) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  rw [← Finset.sum_mul, b.zero_sum, zero_mul]

private lemma abs_eq_max_parts (t : ℝ) :
    |t| = max t 0 + max (-t) 0 := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), add_zero]
  · rw [abs_of_nonpos ht, max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_add]

private lemma balance_total_norm {X : Set (Euc n)} (b : Balance K X i) :
    (∑ j, ∑ l, |b.cov j l|) = 2 + b.mass := by
  calc
    _ = ∑ j, ((max (b.cov j i) 0 + max (-b.cov j i) 0) +
        offNorm i (b.cov j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [sum_at_coord i, ← abs_eq_max_parts, offNorm]
    _ = 2 + b.mass := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, b.positive, b.negative,
        Balance.mass]
      ring

private lemma box_form_lower (u : Coords n) (hr : 0 ≤ r)
    (hi : box z r ⊆ K) (hs : ∀ y ∈ K, form u y ≤ form u x) :
    form u z + r * (∑ l, |u l|) ≤ form u x := by
  let y : Euc n := WithLp.toLp 2
    (fun l : Fin n => z l + (if 0 ≤ u l then r else -r))
  have hy : y ∈ box z r := by
    intro l
    change |z l + (if 0 ≤ u l then r else -r) - z l| ≤ r
    rw [add_sub_cancel_left]
    split <;> simp [abs_of_nonneg hr]
  calc
    form u z + r * (∑ l, |u l|) = form u y := by
      rw [form_apply, form_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      change u l * z l + r * |u l| =
        u l * (z l + (if 0 ≤ u l then r else -r))
      by_cases hl : 0 ≤ u l
      · rw [if_pos hl, abs_of_nonneg hl]
        ring
      · rw [if_neg hl, abs_of_neg (lt_of_not_ge hl)]
        ring
    _ ≤ form u x := hs y (hi hy)

theorem balance_lower {X : Set (Euc n)} (b : Balance K X i)
    (hr : 0 ≤ r) (hi : box z r ⊆ K) :
    r*(2+b.mass) ≤ b.cost := by
  have hz : (∑ j, form (b.cov j) z) = 0 := by
    simp only [form_apply]
    exact balance_translation_zero b z Finset.univ
  calc
    r * (2 + b.mass) =
        ∑ j, (form (b.cov j) z + r * (∑ l, |b.cov j l|)) := by
      rw [Finset.sum_add_distrib, hz, zero_add, ← Finset.mul_sum,
        balance_total_norm b]
    _ ≤ b.cost := by
      unfold Balance.cost
      apply Finset.sum_le_sum
      intro j _
      exact box_form_lower (b.cov j) hr hi (b.support j)

private lemma interval_mul_upper {a d t u : ℝ} (hu : a ≤ u ∧ u ≤ d) :
    t * u ≤ max t 0 * d - max (-t) 0 * a := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left hu.2 ht
  · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_mul,
      neg_mul, zero_sub, neg_neg]
    exact mul_le_mul_of_nonpos_left hu.1 ht

private lemma form_upper_bound (u : Coords n) {c : Euc n} {a d : ℝ}
    (hx : a ≤ x i ∧ x i ≤ d)
    (ho : ∀ l, l ≠ i → |x l - c l| ≤ 0.26) :
    form u x ≤ (max (u i) 0 * d - max (-u i) 0 * a) +
      ((∑ l ∈ Finset.univ.erase i, u l * c l) + 0.26 * offNorm i u) := by
  rw [form_apply, sum_at_coord i]
  refine add_le_add (interval_mul_upper hx) ?_
  rw [offNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l hl
  have hcl := ho l (Finset.mem_erase.mp hl).1
  calc
    u l * x l = u l * c l + u l * (x l - c l) := by ring
    _ ≤ u l * c l + 0.26 * |u l| := by
      refine add_le_add le_rfl ?_
      calc
        u l * (x l - c l) ≤ |u l * (x l - c l)| := le_abs_self _
        _ = |x l - c l| * |u l| := by rw [abs_mul, mul_comm]
        _ ≤ 0.26 * |u l| := mul_le_mul_of_nonneg_right hcl (abs_nonneg _)

theorem balance_upper {X : Set (Euc n)} (b : Balance K X i) {c : Euc n}
    {a d : ℝ} (h : ∀ x ∈ X, a ≤ x i ∧ x i ≤ d)
    (ho : ∀ x ∈ X, ∀ l, l ≠ i → |x l-c l| ≤ 0.26) :
    b.cost ≤ d-a+0.26*b.mass := by
  calc
    b.cost ≤ ∑ j, ((max (b.cov j i) 0 * d - max (-b.cov j i) 0 * a) +
        ((∑ l ∈ Finset.univ.erase i, b.cov j l * c l) +
          0.26 * offNorm i (b.cov j))) := by
      unfold Balance.cost
      apply Finset.sum_le_sum
      intro j _
      exact form_upper_bound (b.cov j) (h _ (b.mem j)) (ho _ (b.mem j))
    _ = d - a + 0.26 * b.mass := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, b.positive, b.negative,
        balance_translation_zero b c (Finset.univ.erase i), ← Finset.mul_sum,
        Balance.mass]
      ring

end NearCube
