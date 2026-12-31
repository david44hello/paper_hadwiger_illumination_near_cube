-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

def balancedChoices (H : Finset (Fin m)) (a : ℕ) (u : Fin m → ℝ) : Finset (Finset (Fin m)) :=
  (H.powersetCard a).filter fun A => 2 * (∑ i ∈ A, u i) ≤ ∑ i ∈ H, u i

theorem disjoint_count (ha : A ∈ H.powersetCard a) :
    ((H.powersetCard a).filter (Disjoint A)).card = (H.card-a).choose a := by
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ha
  have he : (H.powersetCard a).filter (Disjoint A) = (H \ A).powersetCard a := by
    ext B
    rw [Finset.mem_filter,Finset.mem_powersetCard,Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨fun _ h => Finset.mem_sdiff.mpr ⟨h1 h,Finset.disjoint_right.mp h3 h⟩,h2⟩
    rintro ⟨h1,h2⟩
    exact ⟨⟨h1.trans Finset.sdiff_subset,h2⟩,
      Finset.disjoint_right.mpr fun _ h => (Finset.mem_sdiff.mp (h1 h)).2⟩
  rw [he,Finset.card_powersetCard,Finset.card_sdiff_of_subset hs,hc]

theorem balanced_count {u : Fin m → ℝ} (hu : ∀ i, 0 ≤ u i) (ha : 2*a ≤ H.card) :
    H.card.choose a ≤ 2 * (balancedChoices H a u).card := by
  let X := H.powersetCard a
  let Y := balancedChoices H a u
  let Z := X \ Y
  let d := (H.card-a).choose a
  have hd : 0 < d := Nat.choose_pos (by omega)
  have hy : Y ⊆ X := Finset.filter_subset _ _
  have hit (A) (hA : A ∈ Z) : X.filter (Disjoint A) ⊆ Y := by
    intro B hB
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hA
    obtain ⟨h3,h4⟩ := Finset.mem_filter.mp hB
    have hlt : (∑ i ∈ H, u i) < 2 * ∑ i ∈ A, u i := by
      exact lt_of_not_ge fun hn => h2 (Finset.mem_filter.mpr ⟨h1,hn⟩)
    have hs := Finset.union_subset (Finset.mem_powersetCard.mp h1).1
      (Finset.mem_powersetCard.mp h3).1
    have he := Finset.sum_le_sum_of_subset_of_nonneg hs (f := u) (fun i _ _ => hu i)
    rw [Finset.sum_union h4] at he
    exact Finset.mem_filter.mpr ⟨h3,by linarith⟩
  have hl : Z.card*d ≤ Y.card*d := by
    calc
      _ = ∑ _A ∈ Z, d := by simp
      _ = ∑ A ∈ Z, (Y.filter (Disjoint A)).card := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have he : Y.filter (Disjoint A) = X.filter (Disjoint A) :=
          Finset.Subset.antisymm (Finset.filter_subset_filter _ hy) (fun _ h =>
            Finset.mem_filter.mpr ⟨hit A hA h,(Finset.mem_filter.mp h).2⟩)
        rw [he]; exact (disjoint_count (Finset.mem_sdiff.mp hA).1).symm
      _ = ∑ A ∈ Z, ∑ B ∈ Y, if Disjoint A B then 1 else 0 := by simp
      _ = ∑ B ∈ Y, (Z.filter (Disjoint B)).card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [← Finset.sum_filter]; simp [disjoint_comm]
      _ ≤ ∑ _B ∈ Y, d := by
        apply Finset.sum_le_sum
        intro B hB
        exact (Finset.card_le_card (Finset.filter_subset_filter (Disjoint B)
          (show Z ⊆ X from Finset.sdiff_subset))).trans_eq (disjoint_count (hy hB))
      _ = _ := by simp
  have hle := Nat.le_of_mul_le_mul_right hl hd
  have he : Z.card = H.card.choose a - Y.card := by
    rw [show Z = X \ Y from rfl,Finset.card_sdiff_of_subset hy]
    simp [X]
  change H.card.choose a ≤ 2*Y.card
  omega

end NearCube
