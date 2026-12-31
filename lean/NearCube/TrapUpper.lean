-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PatchData
public import NearCube.RowMass
public import NearCube.MassBudget

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K X : Set (Euc n)} {w : Word n} {i j : Fin n}
  {G : Finset (Word n)} {p : Word n → Euc n} {γ β η q : ℝ} {f : Coords n}

private lemma trap_coord_bound {x : Euc n}
    (h : 0 ≤ depth w x j ∧ depth w x j ≤ η) :
    |x j - (1 - η / 2) * signedVertex w j| ≤ η / 2 := by
  have hs : signedVertex w j = 1 ∨ signedVertex w j = -1 := by
    change (if w j then (1 : ℝ) else -1) = 1 ∨
      (if w j then (1 : ℝ) else -1) = -1
    cases hb : w j <;> simp
  change 0 ≤ 1 - signedVertex w j * x j ∧
    1 - signedVertex w j * x j ≤ η at h
  obtain ⟨h₁, h₂⟩ := h
  rw [abs_le]
  rcases hs with hs | hs <;> rw [hs] at h₁ h₂ ⊢ <;>
    constructor <;> linarith

private lemma trap_interval_mul {a d t u : ℝ} (hu : a ≤ u ∧ u ≤ d) :
    t * u ≤ max t 0 * d - max (-t) 0 * a := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left hu.2 ht
  · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_mul,
      neg_mul, sub_neg_eq_add, zero_add]
    exact mul_le_mul_of_nonpos_left hu.1 ht

private lemma trap_row_sum (b : Balance K X i) {a d : ℝ}
    (h : ∀ x ∈ X, a ≤ form f x ∧ form f x ≤ d) :
    (∑ j, b.cov j i * form f (b.pts j)) ≤ d - a := by
  calc
    _ ≤ ∑ j, (max (b.cov j i) 0 * d - max (-b.cov j i) 0 * a) := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact trap_interval_mul (t := b.cov j i) (h _ (b.mem j))
    _ = d - a := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        b.positive, b.negative, one_mul, one_mul]

private lemma trap_error_bound (r : Coords n) (hr : r i = 0)
    (he : 0 ≤ η) {x c : Euc n}
    (h : ∀ l, l ≠ i → |x l - c l| ≤ η / 2) :
    form r x ≤ form r c + (η / 2) * offNorm i r := by
  have hs : (∑ l, |r l|) = offNorm i r := by
    unfold offNorm
    rw [← Finset.add_sum_erase _ (fun l => |r l|) (Finset.mem_univ i),
      hr, abs_zero, zero_add]
  rw [← hs, add_comm (form r c), ← sub_le_iff_le_add,
    form_apply, form_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases hl : l = i
  · simp [hl, hr]
  · rw [← mul_sub]
    calc
      _ ≤ |r l * (x l - c l)| := le_abs_self _
      _ = |x l - c l| * |r l| := by rw [abs_mul, mul_comm]
      _ ≤ (η / 2) * |r l| :=
        mul_le_mul (h l hl) le_rfl (abs_nonneg _) (div_nonneg he (by norm_num))

private lemma trap_residue_zero (b : Balance K X i) (f : Coords n)
    (c : Euc n) :
    (∑ j, form (fun l => b.cov j l - b.cov j i * f l) c) = 0 := by
  simp only [form_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
    b.zero_sum l, b.zero_sum i]
  simp

private lemma trap_form_split (u f : Coords n) (i : Fin n) (x : Euc n) :
    form u x = u i * form f x + form (fun l => u l - u i * f l) x := by
  simp only [form_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem trap_upper (b : Balance K X i) (ht : trapped X p i w η q)
    (he : 0 ≤ η) (hf : f i = 1) (hq : offNorm i f ≤ q) :
    b.cost ≤ rowGap p i w f + (η/2) * b.residue f := by
  let c : Euc n := (1 - η / 2) • signedVertex w
  let r : Fin b.size → Coords n :=
    fun j l => b.cov j l - b.cov j i * f l
  have hrow : (∑ j, b.cov j i * form f (b.pts j)) ≤ rowGap p i w f := by
    unfold rowGap
    exact trap_row_sum b (ht.2 f hf hq)
  have hz : (∑ j, form (r j) c) = 0 :=
    trap_residue_zero b f c
  have hres : (∑ j, form (r j) (b.pts j)) ≤ (η / 2) * b.residue f := by
    calc
      _ ≤ ∑ j, (form (r j) c + (η / 2) * offNorm i (r j)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hr : r j i = 0 := by simp [r, hf]
        refine trap_error_bound (r j) hr he ?_
        intro l hl
        change |b.pts j l - (1 - η / 2) * signedVertex w l| ≤ η / 2
        exact trap_coord_bound (ht.1 _ (b.mem j) l hl)
      _ = (η / 2) * b.residue f := by
        change _ = (η / 2) * ∑ j, offNorm i (r j)
        rw [Finset.sum_add_distrib, hz, zero_add, Finset.mul_sum]
  calc
    b.cost = (∑ j, b.cov j i * form f (b.pts j)) +
        ∑ j, form (r j) (b.pts j) := by
      unfold Balance.cost
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact trap_form_split (b.cov j) f i (b.pts j)
    _ ≤ rowGap p i w f + (η / 2) * b.residue f :=
      add_le_add hrow hres

end NearCube
