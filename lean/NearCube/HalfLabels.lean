-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.HalfData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

theorem half_list_small (i : Fin n) (w : Word n) :
    (Finset.univ.image fun A : Finset (Fin n) => inward w (halfEntry i A)).card < 2^n := by
  let f : Finset (Fin n) → Euc n := fun A => inward w (halfEntry i A)
  have hcoll : f ∅ = f {i} := congrArg (inward w) (halfEntry_example i)
  change (Finset.univ.image f).card < 2^n
  calc
    _ < (Finset.univ : Finset (Finset (Fin n))).card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro heq
      have hinj := Finset.card_image_iff.mp heq
      have he : (∅ : Finset (Fin n)) = {i} :=
        hinj (Finset.mem_univ _) (Finset.mem_univ _) hcoll
      have hi : i ∈ (∅ : Finset (Fin n)) := by
        rw [he]
        simp
      simp at hi
    _ = 2^n := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

theorem half_list_covers_tests (i : Fin n) {P : Coords n → Prop}
    (h : ∀ A, P (halfEntry i A)) :
    P (shared i) ∧ (∀ j, j ≠ i → ∀ b, P (neighbor i j b)) ∧
    ∀ A : Finset (Fin n), 2 ≤ (A.erase i).card → P (basicSign A) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [halfEntry] using h ∅
  · intro j hji b
    have aux (A : Finset (Fin n)) (hA : A.erase i = {j}) :
        P (neighbor i j (decide (i ∈ A))) := by
      have hc : (A.erase i).card = 1 := by simp [hA]
      have h0 : (A.erase i).card ≠ 0 := by omega
      have hj : (Finset.card_eq_one.mp hc).choose = j := by
        have hs := (Finset.card_eq_one.mp hc).choose_spec.symm.trans hA
        simpa using hs
      have ha := h A
      rw [halfEntry, if_neg h0, dif_pos hc, hj] at ha
      exact ha
    have hij : i ≠ j := Ne.symm hji
    have hnot : i ∉ ({j} : Finset (Fin n)) := by simp [hij]
    cases b
    · have he : ({j} : Finset (Fin n)).erase i = {j} :=
        Finset.erase_eq_of_notMem hnot
      simpa [hij] using aux {j} he
    · have he : (insert i ({j} : Finset (Fin n))).erase i = {j} :=
        Finset.erase_insert hnot
      simpa using aux (insert i {j}) he
  · intro A hA
    have h0 : (A.erase i).card ≠ 0 := by omega
    have h1 : (A.erase i).card ≠ 1 := by omega
    simpa only [halfEntry, if_neg h0, dif_neg h1] using h A

end NearCube
