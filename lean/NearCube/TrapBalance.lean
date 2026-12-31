-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PatchData
public import NearCube.NormalsZero
public import NearCube.NormalsCompact
public import NearCube.BalanceExist

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K X : Set (Euc n)} {w : Word n} {i j : Fin n}
  {G : Finset (Word n)} {p : Word n → Euc n} {γ β η q : ℝ} {f : Coords n}

private lemma trap_support_lower {a : Coords n} {x : Euc n}
    (hin : box (0 : Euc n) (1/2) ⊆ K)
    (hsup : ∀ y ∈ K, form a y ≤ form a x) :
    (1/2 : ℝ) * (∑ j, |a j|) ≤ form a x := by
  let y : Euc n := WithLp.toLp 2
    (fun j : Fin n => if 0 ≤ a j then (1/2 : ℝ) else -(1/2 : ℝ))
  have hy : y ∈ box (0 : Euc n) (1/2) := by
    intro j
    change |(if 0 ≤ a j then (1/2 : ℝ) else -(1/2 : ℝ)) - 0| ≤ 1/2
    split <;> norm_num
  refine le_trans ?_ (hsup y (hin hy))
  rw [Finset.mul_sum, form_apply]
  apply Finset.sum_le_sum
  intro j _
  change (1/2 : ℝ) * |a j| ≤
    a j * (if 0 ≤ a j then (1/2 : ℝ) else -(1/2 : ℝ))
  by_cases hj : 0 ≤ a j
  · rw [if_pos hj, abs_of_nonneg hj]
    exact le_of_eq (mul_comm _ _)
  · rw [if_neg hj, abs_of_neg (lt_of_not_ge hj)]
    apply le_of_eq
    ring

private lemma trap_coord_bound {x : Euc n}
    (hd : 0 ≤ depth w x j ∧ depth w x j ≤ η) :
    |x j - signedVertex w j| ≤ η := by
  have hv : signedVertex w j = 1 ∨ signedVertex w j = -1 := by
    change (if w j then (1 : ℝ) else -1) = 1 ∨
      (if w j then (1 : ℝ) else -1) = -1
    cases w j <;> simp
  change 0 ≤ 1 - signedVertex w j * x j ∧
    1 - signedVertex w j * x j ≤ η at hd
  rcases hv with hv | hv <;> rw [hv] at hd ⊢ <;>
    apply abs_le.mpr <;> constructor <;> linarith only [hd.1, hd.2]

private lemma trap_form_bound {a : Coords n} {x : Euc n}
    (ht : trapped X p i w η q) (hx : x ∈ X) (hai : a i = 0) :
    form a x - form a (signedVertex w) ≤ η * (∑ j, |a j|) := by
  rw [form_apply, form_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hji : j = i
  · subst j
    simp [hai]
  · rw [← mul_sub]
    calc
      a j * (x j - signedVertex w j)
          ≤ |a j * (x j - signedVertex w j)| := le_abs_self _
      _ = |x j - signedVertex w j| * |a j| := by
        rw [abs_mul, mul_comm]
      _ ≤ η * |a j| :=
        mul_le_mul_of_nonneg_right
          (trap_coord_bound (ht.1 x hx j hji)) (abs_nonneg _)

private lemma trap_normal_pos
    (hin : box (0 : Euc n) (1/2) ⊆ K)
    (ht : trapped X p i w η q) (he : η < 1/2)
    (a : Coords n) (ha : a ∈ normals K X) (hai : a i = 0) :
    0 < form a (signedVertex w) := by
  obtain ⟨hnorm, x, hx, hsup⟩ := ha
  have hpos : 0 < ∑ j, |a j| := by
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra! hz
      have ha0 : a = 0 := by
        funext j
        exact hz j
      simp [ha0] at hnorm
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _)
      ⟨j, Finset.mem_univ j, abs_pos.mpr hj⟩
  have hlower := trap_support_lower hin hsup
  have hupper := trap_form_bound ht hx hai
  have hstrict := mul_lt_mul_of_pos_right he hpos
  linarith only [hlower, hupper, hstrict]

theorem trap_balance (hn : 1 ≤ n) (h : IsConvexBody K)
    (hin : box (0:Euc n) (1/2) ⊆ K) (ho : K ⊆ Q n)
    (hc : IsCompact X) (hs : X ⊆ frontier K) (hm : ∀ v, ∃ x ∈ X, ¬ Illuminates K v x)
    (ht : trapped X p i w η q) (he : η < 1/2) :
    Nonempty (Balance K X i) := by
  have hcompact := normal_hull_compact K hc
  have hzero := normal_hull_zero h hs hcompact hm hn
  exact balance_exists (v := signedVertex w) hzero (trap_normal_pos hin ht he)

end NearCube
