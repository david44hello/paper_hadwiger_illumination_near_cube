-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S U R T A : Finset (Word m)} {v w : Word m} {i j : Fin m} {c : Bool}

def wordShift (v w : Word m) : Word m := fun k => v k ^^ w k

theorem shift_comm (v w : Word m) : wordShift v w = wordShift w v := by
  funext k; cases h : v k <;> cases h' : w k <;> simp [wordShift,h,h']

theorem shift_cancel (v w : Word m) : wordShift v (wordShift v w) = w := by
  funext k; cases h : v k <;> cases h' : w k <;> simp [wordShift,h,h']

theorem shift_flip (v w : Word m) (i : Fin m) :
    flipAt (wordShift v w) i = wordShift v (flipAt w i) := by
  funext k
  by_cases h : k = i
  · subst k; cases h1 : v i <;> cases h2 : w i <;> simp [wordShift,flipAt,h1,h2]
  simp [wordShift,flipAt,h]

theorem few_hits (U D : Finset (Word m)) :
    ∃ w, 2^m * (U.filter fun v => wordShift w v ∈ D).card ≤ U.card * D.card := by
  let f := fun w => (U.filter fun v => wordShift w v ∈ D).card
  have count (v) : (Finset.univ.filter fun w => wordShift w v ∈ D).card = D.card := by
    have h : (Finset.univ.filter fun w => wordShift w v ∈ D) = D.image (wordShift v) := by
      ext w
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,shift_comm w v]
      constructor
      · exact fun hw => ⟨_,hw,shift_cancel _ _⟩
      rintro ⟨x,hx,rfl⟩
      rw [shift_cancel]; exact hx
    rw [h,Finset.card_image_of_injective _ (Function.LeftInverse.injective (shift_cancel v))]
  have he : ∑ w, f w = U.card * D.card := by
    calc
      _ = ∑ w : Word m, ∑ v ∈ U, (if wordShift w v ∈ D then 1 else 0) := by
        simp [f,← Finset.sum_filter]
      _ = ∑ _v ∈ U, D.card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter,Finset.sum_const,count]
        simp
      _ = _ := by simp
  obtain ⟨w,_,hw⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨w,?_⟩
  have hle := (Finset.sum_le_sum hw).trans he.le
  simpa [Word,f] using hle

theorem thin_cover (U D : Finset (Word m)) (hD : ∀ v : Word m, ∃ i, flipAt v i ∈ D) :
    ∃ A ⊆ U, 2^m * (U.card - A.card) ≤ U.card * D.card ∧ ∀ v ∉ A, hasNeighbor A v := by
  obtain ⟨w,hw⟩ := few_hits U D
  let Z := U.filter (fun v => wordShift w v ∈ D)
  have hZ : Z ⊆ U := Finset.filter_subset _ _
  refine ⟨U \ Z,Finset.sdiff_subset,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset hZ,Nat.sub_sub_self (Finset.card_le_card hZ)]
    exact hw
  intro v _
  obtain ⟨i,hi⟩ := hD (wordShift w v)
  rw [shift_flip] at hi
  exact ⟨i,fun he => (Finset.mem_sdiff.mp he).2
    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1,hi⟩)⟩

end NearCube
