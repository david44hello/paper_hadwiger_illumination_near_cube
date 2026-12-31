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

private lemma trap_mul_bound (a : ℝ) {t r : ℝ} (ht : |t| ≤ r) :
    a * t ≤ r * |a| := by
  calc
    a * t ≤ |a * t| := le_abs_self _
    _ = |t| * |a| := by rw [abs_mul, mul_comm]
    _ ≤ r * |a| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)

private lemma trap_form_upper (u : Coords n) {x c : Euc n} {r : ℝ}
    (hi : |x i| ≤ 1)
    (ho : ∀ l, l ≠ i → |x l - c l| ≤ r) :
    form u x ≤ (max (u i) 0 + max (-u i) 0) +
      ((∑ l ∈ Finset.univ.erase i, u l * c l) + r * offNorm i u) := by
  rw [form_apply, ← Finset.add_sum_erase Finset.univ
    (fun l => u l * x l) (Finset.mem_univ i)]
  refine add_le_add ?_ ?_
  · refine (trap_mul_bound (u i) hi).trans ?_
    rw [one_mul]
    rcases le_total 0 (u i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h),
        add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h),
        zero_add]
  · rw [offNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro l hl
    calc
      u l * x l = u l * c l + u l * (x l - c l) := by ring
      _ ≤ u l * c l + r * |u l| :=
        add_le_add le_rfl (trap_mul_bound (u l) (ho l (Finset.mem_erase.mp hl).1))

private lemma trap_translation_zero (b : Balance K X i) (c : Euc n) :
    (∑ j, ∑ l ∈ Finset.univ.erase i, b.cov j l * c l) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro l _
  rw [← Finset.sum_mul, b.zero_sum l, zero_mul]

theorem trap_mass (b : Balance K X i) (ho : K ⊆ Q n) (hs : X ⊆ K)
    (ht : trapped X p i w η q) (he : 0 ≤ η) :
    b.cost ≤ 2 + (η/2) * b.mass := by
  let c : Euc n := (1 - η/2) • signedVertex w
  have hc : ∀ x ∈ X, ∀ l, l ≠ i → |x l - c l| ≤ η/2 := by
    intro x hx l hl
    obtain ⟨hlo, hhi⟩ := ht.1 x hx l hl
    change 0 ≤ 1 - signedVertex w l * x l at hlo
    change 1 - signedVertex w l * x l ≤ η at hhi
    change |x l - (1 - η/2) * signedVertex w l| ≤ η/2
    have hv : signedVertex w l = 1 ∨ signedVertex w l = -1 := by
      have hval : signedVertex w l = (if w l then (1 : ℝ) else -1) := rfl
      rw [hval]
      split <;> simp
    apply abs_le.mpr
    rcases hv with hv | hv <;> rw [hv] at hlo hhi ⊢ <;>
      constructor <;> linarith only [hlo, hhi, he]
  calc
    b.cost ≤ ∑ j, ((max (b.cov j i) 0 + max (-b.cov j i) 0) +
        ((∑ l ∈ Finset.univ.erase i, b.cov j l * c l) +
          (η/2) * offNorm i (b.cov j))) := by
      unfold Balance.cost
      refine Finset.sum_le_sum ?_
      intro j _
      have hi : |b.pts j i| ≤ 1 := by
        rw [← reflected_abs w (b.pts j) i]
        exact reflected_bound w (ho (hs (b.mem j))) i
      exact trap_form_upper (i := i) (x := b.pts j) (c := c)
        (r := η/2) (b.cov j) hi (hc _ (b.mem j))
    _ = 2 + (η/2) * b.mass := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, b.positive, b.negative,
        trap_translation_zero b c, ← Finset.mul_sum, Balance.mass]
      ring

end NearCube
