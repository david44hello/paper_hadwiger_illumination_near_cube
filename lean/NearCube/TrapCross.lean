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

private def crossCoord (a r : ℝ) : ℝ :=
  if 0 ≤ a then r else -r

private lemma crossCoord_abs (a r : ℝ) (hr : 0 ≤ r) :
    |crossCoord a r| = r := by
  unfold crossCoord
  split <;> simp [abs_of_nonneg hr]

private lemma crossCoord_mul (a r : ℝ) :
    a * crossCoord a r = r * |a| := by
  by_cases h : 0 ≤ a
  · rw [crossCoord, if_pos h, abs_of_nonneg h, mul_comm]
  · rw [crossCoord, if_neg h, abs_of_neg (lt_of_not_ge h)]
    ring

private lemma cross_support_lower (i : Fin n) (u : Coords n) {z : Euc n}
    (hin : thickHalf n 0.316 ⊆ K)
    (hs : ∀ y ∈ K, form u y ≤ form u z) :
    (1/2) * (∑ l, |u l|) + 0.316 * |u i| ≤ form u z := by
  let y : Euc n :=
    WithLp.toLp 2 (fun l => crossCoord (u l) (1/2))
  let x : Euc n :=
    WithLp.toLp 2 (fun l => y l + if l = i then crossCoord (u i) 0.316 else 0)
  have hy : y ∈ box (0 : Euc n) (1/2) := by
    intro l
    change |crossCoord (u l) (1/2) - (0 : ℝ)| ≤ 1/2
    rw [sub_zero]
    exact le_of_eq (crossCoord_abs (u l) (1/2) (by norm_num))
  have hx : x ∈ thickHalf n 0.316 := by
    refine ⟨y, hy, ?_⟩
    have hd (l : Fin n) :
        |x l - y l| = if l = i then (0.316 : ℝ) else 0 := by
      change |(y l + (if l = i then crossCoord (u i) 0.316 else 0)) - y l| = _
      rw [add_sub_cancel_left]
      by_cases h : l = i
      · simp only [if_pos h]
        exact crossCoord_abs (u i) 0.316 (by norm_num)
      · simp [h]
    simp [hd]
  have hval (l : Fin n) :
      u l * x l = (1/2) * |u l| +
        (if l = i then 0.316 * |u i| else 0) := by
    change u l * (crossCoord (u l) (1/2) +
      (if l = i then crossCoord (u i) 0.316 else 0)) = _
    rw [mul_add, crossCoord_mul]
    by_cases h : l = i
    · subst l
      simp [crossCoord_mul]
    · simp [h]
  calc
    (1/2) * (∑ l, |u l|) + 0.316 * |u i| = form u x := by
      rw [form_apply]
      simp [hval, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ form u z := hs x (hin hx)

private lemma cross_abs_parts (t : ℝ) :
    |t| = max t 0 + max (-t) 0 := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, max_eq_left h,
      max_eq_right (neg_nonpos.mpr h), add_zero]
  · rw [abs_of_nonpos h, max_eq_right h,
      max_eq_left (neg_nonneg.mpr h), zero_add]

private lemma cross_abs_sum (b : Balance K X i) :
    (∑ j, |b.cov j i|) = 2 := by
  simp only [cross_abs_parts, Finset.sum_add_distrib, b.positive, b.negative]
  norm_num

private lemma cross_total_norm (b : Balance K X i) :
    (∑ j, ∑ l, |b.cov j l|) = 2 + b.mass := by
  calc
    (∑ j, ∑ l, |b.cov j l|) =
        ∑ j, (|b.cov j i| + offNorm i (b.cov j)) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      unfold offNorm
      exact (Finset.add_sum_erase Finset.univ
        (fun l => |b.cov j l|) (Finset.mem_univ i)).symm
    _ = 2 + b.mass := by
      unfold Balance.mass
      rw [Finset.sum_add_distrib, cross_abs_sum b]

theorem trap_cross (b : Balance K X i) (hin : thickHalf n 0.316 ⊆ K) :
    (1/2)*(2+b.mass) + 2*0.316 ≤ b.cost := by
  calc
    (1/2)*(2+b.mass) + 2*0.316 =
        (1/2) * (∑ j, ∑ l, |b.cov j l|) +
          0.316 * (∑ j, |b.cov j i|) := by
      rw [cross_total_norm b, cross_abs_sum b, mul_comm (0.316 : ℝ) 2]
    _ ≤ b.cost := by
      unfold Balance.cost
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro j _
      exact cross_support_lower i (b.cov j) hin (b.support j)

end NearCube
