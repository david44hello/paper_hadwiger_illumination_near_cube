-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EqualData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {H : Finset (Fin m)} {y : Euc m} {b v : Word m}
  {u : Coords m} {a : Word m → Coords m}

private lemma equal_signed_abs (u : Coords m) (v : Word m) (i : Fin m) :
    |u i * diagonal v i| = |u i| := by
  rcases diagonal_entry v i with h | h <;> simp [h]

private lemma equal_inner_signed (hs : shape H v u) {i : Fin m} (hi : i ∈ H) :
    u i * diagonal v i = |u i| := by
  have hn : 0 ≤ u i * diagonal v i := le_trans zero_le_one (hs.1 i hi)
  exact (abs_of_nonneg hn).symm.trans (equal_signed_abs u v i)

private lemma equal_outer_nonneg (hs : shape H v u) (i : Fin m) (hi : i ∈ Hᶜ) :
    0 ≤ u i * diagonal v i + 1 := by
  have ha : |u i * diagonal v i| = 1 :=
    (equal_signed_abs u v i).trans (hs.2.1 i (Finset.mem_compl.mp hi))
  have hn := (abs_le.mp ha.le).1
  linarith only [hn]

private lemma equal_shape_balance (hm : m = 3*k) (hH : H.card = k)
    (hs : shape H v u) :
    (∑ i ∈ H, (|u i| - 2)) +
      (∑ i ∈ Hᶜ, (u i * diagonal v i + 1)) = 0 := by
  have hc : (Hᶜ).card = 2 * k := by
    rw [Finset.card_compl, Fintype.card_fin, hH]
    omega
  have hin : (∑ i ∈ H, |u i|) = ∑ i ∈ H, u i * diagonal v i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact (equal_inner_signed hs hi).symm
  have hz : (∑ i ∈ H, |u i|) + (∑ i ∈ Hᶜ, u i * diagonal v i) = 0 := by
    rw [hin, Finset.sum_add_sum_compl]
    exact (form_apply u (diagonal v)).symm.trans hs.2.2
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, hH, hc]
  push_cast
  linarith only [hz]

private lemma equal_flip_sum (S : Finset (Word m)) (i : Fin m)
    (hflip : ∀ w ∈ S, flipAt w i ∈ S) (f : Word m → ℝ) :
    (∑ w ∈ S, f (flipAt w i)) = ∑ w ∈ S, f w := by
  refine Finset.sum_bij (fun w _ => flipAt w i) ?_ ?_ ?_ ?_
  · intro w hw
    exact hflip w hw
  · intro w hw z hz h
    simpa only [flip_twice] using congrArg (fun x : Word m => flipAt x i) h
  · intro w hw
    exact ⟨flipAt w i, hflip w hw, flip_twice w i⟩
  · intro w hw
    rfl

private lemma equal_edge_zero (S : Finset (Word m)) (D : Word m → Fin m → ℝ)
    (hflip : ∀ i ∈ H, ∀ w ∈ S, flipAt w i ∈ S)
    (hrow : ∀ w ∈ S, (∑ i ∈ H, D w i) ≤ 0)
    (hedge : ∀ i ∈ H, ∀ w ∈ S, 0 ≤ D w i + D (flipAt w i) i) :
    ∀ i ∈ H, ∀ w ∈ S, D w i + D (flipAt w i) i = 0 := by
  have hcol : ∀ i ∈ H,
      0 ≤ ∑ w ∈ S, (D w i + D (flipAt w i) i) := by
    intro i hi
    exact Finset.sum_nonneg (hedge i hi)
  have htotal :
      (∑ i ∈ H, ∑ w ∈ S, (D w i + D (flipAt w i) i)) ≤ 0 := by
    calc
      _ = ∑ i ∈ H, 2 * (∑ w ∈ S, D w i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hperm : (∑ w ∈ S, D (flipAt w i) i) = ∑ w ∈ S, D w i :=
          equal_flip_sum S i (hflip i hi) (fun w => D w i)
        rw [Finset.sum_add_distrib, hperm, two_mul]
      _ = 2 * (∑ w ∈ S, ∑ i ∈ H, D w i) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 0 := by
        have hn : (∑ w ∈ S, ∑ i ∈ H, D w i) ≤ 0 :=
          Finset.sum_nonpos hrow
        linarith only [hn]
  intro i hi w hw
  have h₁ := Finset.single_le_sum (hedge i hi) hw
  have h₂ := Finset.single_le_sum hcol hi
  exact le_antisymm (h₁.trans (h₂.trans htotal)) (hedge i hi w hw)

theorem equal_sum (hm : m = 3*k) (hH : H.card = k) (b : Word m)
    (hs : ∀ v, outerMatch H b v → shape H v (a v))
    (he : ∀ v, outerMatch H b v → ∀ i ∈ H,
      4 ≤ |a v i| + |a (flipAt v i) i| ∧
      (|a v i| + |a (flipAt v i) i| = 4 → |a v i| = 2)) :
    ∀ v, outerMatch H b v → exactShape H v (a v) := by
  let S : Finset (Word m) := Finset.univ.filter (outerMatch H b)
  have hmem (w : Word m) : w ∈ S ↔ outerMatch H b w := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hflip : ∀ i ∈ H, ∀ w ∈ S, flipAt w i ∈ S := by
    intro i hi w hw
    apply (hmem (flipAt w i)).mpr
    intro j hj
    have hji : j ≠ i := by
      intro h
      subst j
      exact hj hi
    simpa only [flipAt, Function.update_of_ne hji] using (hmem w).mp hw j hj
  let D : Word m → Fin m → ℝ := fun w i => |a w i| - 2
  have hrow : ∀ w ∈ S, (∑ i ∈ H, D w i) ≤ 0 := by
    intro w hw
    have h := hs w ((hmem w).mp hw)
    have hn := Finset.sum_nonneg (equal_outer_nonneg h)
    have hz := equal_shape_balance hm hH h
    dsimp only [D]
    linarith only [hn, hz]
  have hedge : ∀ i ∈ H, ∀ w ∈ S, 0 ≤ D w i + D (flipAt w i) i := by
    intro i hi w hw
    dsimp only [D]
    linarith only [(he w ((hmem w).mp hw) i hi).1]
  have hz := equal_edge_zero S D hflip hrow hedge
  intro w hw
  have h := hs w hw
  have htwo : ∀ i ∈ H, |a w i| = 2 := by
    intro i hi
    apply (he w hw i hi).2
    have heq := hz i hi w ((hmem w).mpr hw)
    dsimp only [D] at heq
    linarith only [heq]
  have hin : (∑ i ∈ H, (|a w i| - 2)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    exact sub_eq_zero.mpr (htwo i hi)
  have hout := equal_shape_balance hm hH h
  rw [hin, zero_add] at hout
  intro i
  by_cases hi : i ∈ H
  · rw [if_pos hi, equal_inner_signed h hi, htwo i hi]
  · rw [if_neg hi]
    have hi' : i ∈ Hᶜ := Finset.mem_compl.mpr hi
    have hle := Finset.single_le_sum (equal_outer_nonneg h) hi'
    have hn := equal_outer_nonneg h i hi'
    linarith only [hle, hn, hout]

end NearCube
