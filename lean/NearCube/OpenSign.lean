-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {a b : Coords m} {v w : Word m}
  {i : Fin m} {A : Finset (Word m)}

private lemma form_inwardAt (a : Coords m) (v : Word m) (u : Coords m) :
    form a (inwardAt v u) = ∑ l, a l * trialSign v l * u l := by
  rw [form_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inwardAt]
  change a l * (trialSign v l * u l) = a l * trialSign v l * u l
  ring

private lemma trialSign_flipAt_self (v : Word m) (i : Fin m) :
    trialSign (flipAt v i) i = -trialSign v i := by
  cases h : v i <;> simp [trialSign, flipAt, h]

private lemma trialSign_flipAt_ne (v : Word m) {i l : Fin m} (h : l ≠ i) :
    trialSign (flipAt v i) l = trialSign v l := by
  simp [trialSign, flipAt, h]

theorem preferred_inward (ha : a ≠ 0) (hp : prefers a v)
    {d : Euc m} (hd : pointsIn v d) : form a d < 0 := by
  rcases hd with ⟨u, hu, rfl⟩
  rw [form_inwardAt]
  have hsum : ∑ l : Fin m, a l * trialSign v l * u l = -(∑ l : Fin m, |a l| * u l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hp l, neg_mul]
  rw [hsum, neg_lt_zero]
  have hex : ∃ j : Fin m, a j ≠ 0 := by
    by_contra h
    apply ha
    funext j
    change a j = 0
    by_contra hj
    exact h ⟨j, hj⟩
  rcases hex with ⟨j, hj⟩
  rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun l => |a l| * u l) (Finset.mem_univ j)]
  have hpos : 0 < |a j| * u j := mul_pos (abs_pos.mpr hj) (hu j)
  have hrest : 0 ≤ ∑ l ∈ Finset.univ.erase j, |a l| * u l :=
    Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg (a l)) (le_of_lt (hu l))
  linarith

theorem preferred_adjacent (hp : prefers a v) {w : Coords m} (hw : ∀ i, 0 < w i)
    (hl : ∃ j, j ≠ i ∧ |a i| * w i < |a j| * w j) :
    form a (inwardAt (flipAt v i) w) < 0 := by
  rcases hl with ⟨j, hji, hlt⟩
  rw [form_inwardAt]
  rw [← Finset.add_sum_erase (s := Finset.univ)
    (f := fun l => a l * trialSign (flipAt v i) l * w l) (Finset.mem_univ i)]
  have hi : a i * trialSign (flipAt v i) i * w i = |a i| * w i := by
    rw [trialSign_flipAt_self, mul_neg, hp i, neg_neg]
  have hother : ∑ l ∈ Finset.univ.erase i, a l * trialSign (flipAt v i) l * w l =
      -(∑ l ∈ Finset.univ.erase i, |a l| * w l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [trialSign_flipAt_ne v (Finset.mem_erase.mp hl).1, hp l, neg_mul]
  rw [hi, hother]
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase (s := Finset.univ.erase i) (f := fun l => |a l| * w l) hj]
  have hrest : 0 ≤ ∑ l ∈ (Finset.univ.erase i).erase j, |a l| * w l :=
    Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg (a l)) (le_of_lt (hw l))
  linarith

end NearCube
