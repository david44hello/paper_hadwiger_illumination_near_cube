-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenSign

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)}
  {x z : Euc m} {v u : Word m} {i j : Fin m} {A : Finset (Word m)}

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

theorem open_third (hm : 3 ≤ m) {a : Coords m} (hp : prefers a v)
    {w : Coords m} (hw : ∀ k, 0 < w k) (ha : ∀ k, 0 < |a k|)
    (hij : i ≠ j) (hl : |a i| * w i ≤ |a j| * w j) :
    form a (inwardAt (flipAt v i) w) < 0 := by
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
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase (s := Finset.univ.erase i) (f := fun l => |a l| * w l) hj]
  have hne : ((Finset.univ.erase i).erase j).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem hj,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  have hrest : 0 < ∑ l ∈ (Finset.univ.erase i).erase j, |a l| * w l :=
    Finset.sum_pos (fun l _ => mul_pos (ha l) (hw l)) hne
  linarith

end NearCube
