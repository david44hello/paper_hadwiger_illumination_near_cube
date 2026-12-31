-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeFew
public import NearCube.CodeData
public import NearCube.OpenFiber

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S U R T A : Finset (Word m)} {v w : Word m} {i j : Fin m} {c : Bool}

def flipSet (v : Word m) : Finset (Word m) := Finset.univ.image (flipAt v)

theorem flip_two (v w : Word m) (hv : v ≠ w) :
    (flipSet v ∩ flipSet w).card ≤ 2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hs : flipSet v ∩ flipSet w ⊆ ({flipAt v i,flipAt w i} : Finset (Word m)) := by
    intro u hu
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hu
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h1
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h2
    by_cases h : i = j
    · subst j; exact Finset.mem_insert.mpr (Or.inl hj.symm)
    by_cases h' : i = k
    · subst k; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hk.symm))
    exact (hi (by simpa [flipAt,h,h'] using congrFun (hj.trans hk.symm) i)).elim
  exact (Finset.card_le_card hs).trans Finset.card_le_two

theorem thin_small (hm : 1 ≤ m) (hs : U.card < (m+1)^2/4) :
    ∃ A ⊆ U, U.card ≤ A.card + U.card / m ∧ ∀ v ∉ A, hasNeighbor A v := by
  let H := Finset.univ.filter fun v : Word m => flipSet v ⊆ U
  have hc (v) (_ : v ∈ H) : (flipSet v).card = m := by
    rw [flipSet,Finset.card_image_of_injective _ (flip_bit_inj v),Finset.card_univ,Fintype.card_fin]
  obtain ⟨B,hB,hc',hh⟩ := choose_few hm hs hc (fun _ h => (Finset.mem_filter.mp h).2) flip_two
  refine ⟨U \ B,Finset.sdiff_subset,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset hB]; omega
  intro v hv
  by_cases h : flipSet v ⊆ U
  · obtain ⟨w,hw⟩ := hh v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h1
    exact ⟨i,fun he => (Finset.mem_sdiff.mp he).2 h2⟩
  obtain ⟨u,h1,h2⟩ := Finset.not_subset.mp h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h1
  exact ⟨i,fun he => h2 (Finset.mem_sdiff.mp he).1⟩

theorem small_code_upper {F : Set (Euc m)} (hm : 3 ≤ m) (hF : IsConvexBody F)
    (ho : F ⊆ unitCube m) (he : meetsOpenEdges F)
    (h : U ⊆ absent F) (hu : separated 2 U) (hs : U.card < (m+1)^2/4) :
    illuminationNumber F + U.card ≤ 2^m + U.card / m := by
  obtain ⟨A,hA,hc,hn⟩ := thin_small (by omega) hs
  have ha : separated 2 A := fun v hv w hw => hu v (hA hv) w (hA hw)
  have hle := open_fiber hm hF.isCompact hF.convex ho he (hA.trans h) ha hn
  omega

end NearCube
