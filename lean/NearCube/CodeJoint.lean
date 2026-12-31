-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatRange

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {C U E : Finset (Word m)} {v w : Word m} {c : Bool}
  {S A : Finset (Word (m+1))} {x y : Word (m+1)}

def pairLifts (U E : Finset (Word m)) : Finset (Word (m+1)) :=
  liftSet true U ∪ liftSet false E

@[simp] theorem in_lift_set :
    x ∈ liftSet c U ↔ dropBit x ∈ U ∧ oddWord x = c := by
  constructor
  · intro hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    simp [hu]
  rintro ⟨hx,rfl⟩
  exact Finset.mem_image.mpr ⟨_,hx,lift_drop x⟩

@[simp] theorem card_lift_set (c : Bool) (U : Finset (Word m)) :
    (liftSet c U).card = U.card := Finset.card_image_of_injective _ (lift_inj c)

theorem pair_lifts_card (U E : Finset (Word m)) :
    (pairLifts U E).card = U.card + E.card := by
  have hd : Disjoint (liftSet true U) (liftSet false E) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (by decide : true ≠ false) ((in_lift_set.mp hx).2.symm.trans (in_lift_set.mp hy).2)
  rw [pairLifts,Finset.card_union_of_disjoint hd,card_lift_set,card_lift_set]

theorem lift_separated (c : Bool) (U : Finset (Word m)) : separated 2 (liftSet c U) := by
  intro x hx y hy
  exact color_separated c x (in_color.mpr (in_lift_set.mp hx).2)
    y (in_color.mpr (in_lift_set.mp hy).2)

theorem drop_separated (hs : separated 2 A) : Set.InjOn dropBit (A : Set (Word (m+1))) := by
  intro x hx y hy he
  by_cases hh : oddWord x = oddWord y
  · exact same_lift he hh
  have hf : flipAt x 0 = y := same_lift (by simpa using he)
    (by rw [odd_flip]; cases hx' : oddWord x <;> cases hy' : oddWord y <;> simp_all)
  exact (independent_flip hs hx 0 (hf.symm ▸ hy)).elim

theorem drop_subset (hE : E ⊆ U) (h : A ⊆ pairLifts U E) : A.image dropBit ⊆ U := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  rcases Finset.mem_union.mp (h hx) with h1|h2
  · exact (in_lift_set.mp h1).1
  exact hE (in_lift_set.mp h2).1

theorem pair_lifts_max (hE : E ⊆ U) :
    maxSeparated 2 (pairLifts U E) = U.card := by
  apply le_antisymm
  · refine Finset.sup_le fun A hA => ?_
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hA
    have hle := Finset.card_le_card (drop_subset hE (Finset.mem_powerset.mp h1))
    rwa [Finset.card_image_of_injOn (drop_separated h2)] at hle
  nth_rw 1 [← card_lift_set true U]
  -- Use a single parity across all pairs.
  have h : liftSet true U ⊆ pairLifts U E := Finset.subset_union_left
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h,lift_separated _ _⟩)

end NearCube
