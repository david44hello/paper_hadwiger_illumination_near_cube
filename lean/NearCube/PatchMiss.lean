-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

private lemma patch_flip_changed (w : Word n) (i : Fin n) :
    flipAt w i i ≠ w i := by
  unfold flipAt
  rw [Function.update_self]
  cases w i <;> decide

private lemma patch_flip_other (w : Word n) {i j : Fin n} (hji : j ≠ i) :
    flipAt w i j = w j := by
  unfold flipAt
  rw [Function.update_of_ne hji]

private lemma patch_flip_ne (w : Word n) (i : Fin n) :
    flipAt w i ≠ w := by
  intro he
  exact patch_flip_changed w i (congrFun he i)

private lemma patch_flip_injective (w : Word n) :
    Function.Injective (flipAt w) := by
  intro i j he
  by_contra hij
  exact patch_flip_changed w i ((congrFun he i).trans (patch_flip_other w hij))

private lemma patch_flip_dist (w : Word n) (i : Fin n) :
    hammingDist (flipAt w i) w = 1 := by
  unfold hammingDist
  apply Finset.card_eq_one.mpr
  refine ⟨i, ?_⟩
  ext k
  by_cases hk : k = i
  · subst k
    simp [patch_flip_changed]
  · simp [hk, patch_flip_other w hk]

private lemma patch_flip_mem (w : Word n) (i j : Fin n) :
    flipAt w j ∈ patch w i := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩
  simp [patch_flip_dist]

private def patchEntry (w z : Word n) (i : Fin n) (A h : ℝ) : Euc n :=
  if hz : ∃ j, flipAt w j = z then
    inward w (singleTest i hz.choose A h)
  else diagonal z

private lemma patchEntry_flip (w : Word n) (i j : Fin n) (A h : ℝ) :
    patchEntry w (flipAt w j) i A h = inward w (singleTest i j A h) := by
  have hz : ∃ k, flipAt w k = flipAt w j := ⟨j, rfl⟩
  unfold patchEntry
  rw [dif_pos hz, patch_flip_injective w hz.choose_spec]

private lemma patchEntry_far {z : Word n} (i : Fin n) (A h : ℝ)
    (hd : 2 ≤ hammingDist z w) :
    patchEntry w z i A h = diagonal z := by
  have hn : ¬ ∃ j, flipAt w j = z := by
    rintro ⟨j, rfl⟩
    rw [patch_flip_dist] at hd
    omega
  unfold patchEntry
  rw [dif_neg hn]

theorem patch_miss (hf : failed K w i) (A h B g : ℝ) (v : Euc n) :
    ∃ x ∈ residualSet K w i A h B g, ¬ Illuminates K v x := by
  let S := ((patch w i).erase w).erase (flipAt w i)
  let f : Word n → Euc n := fun z =>
    if z i = w i then patchEntry w z i A h
    else patchEntry (flipAt w i) z i B g
  let V : Finset (Euc n) := insert v (S.image f)
  have hw : w ∈ patch w i := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩
    simp [hammingDist]
  have hw' : flipAt w i ∈ (patch w i).erase w :=
    Finset.mem_erase.mpr ⟨patch_flip_ne w i, patch_flip_mem w i i⟩
  have hsmall : V.card < (patch w i).card := by
    have h₁ := Finset.card_erase_add_one hw
    have h₂ : S.card + 1 = ((patch w i).erase w).card :=
      Finset.card_erase_add_one hw'
    have h₃ : (S.image f).card ≤ S.card := Finset.card_image_le
    have h₄ : V.card ≤ (S.image f).card + 1 := Finset.card_insert_le _ _
    omega
  obtain ⟨x, hx, hm⟩ := hf V hsmall
  have hmiss : ∀ z ∈ S, ¬ Illuminates K (f z) x := by
    intro z hz
    apply hm
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
  refine ⟨x, ⟨hx, ?_⟩, hm v (Finset.mem_insert_self _ _)⟩
  constructor
  · intro j hji
    have hl : flipAt w j ∈ S := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr
        ⟨patch_flip_ne w j, patch_flip_mem w i j⟩⟩
      intro he
      exact hji (patch_flip_injective w he)
    have hbit : flipAt (flipAt w i) j i ≠ w i := by
      rw [patch_flip_other (flipAt w i) hji.symm]
      exact patch_flip_changed w i
    have hr : flipAt (flipAt w i) j ∈ S := by
      refine Finset.mem_erase.mpr ⟨patch_flip_ne (flipAt w i) j,
        Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
      · intro he
        exact hbit (congrFun he i)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
        simp [patch_flip_dist]
    have hleft := hmiss _ hl
    have hright := hmiss _ hr
    dsimp only [f] at hleft hright
    rw [if_pos (patch_flip_other w hji.symm), patchEntry_flip] at hleft
    rw [if_neg hbit, patchEntry_flip] at hright
    exact ⟨hleft, hright⟩
  · intro z hz hd he
    have hz' : z ∈ S := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hz⟩⟩
      · intro heq
        rw [heq] at he
        simp [hammingDist] at he
      · intro heq
        rw [heq] at hd
        simp [hammingDist] at hd
    have heq : f z = diagonal z := by
      dsimp only [f]
      split
      · exact patchEntry_far i A h hd
      · exact patchEntry_far i B g he
    have hmz := hmiss z hz'
    rw [heq] at hmz
    exact hmz

end NearCube
