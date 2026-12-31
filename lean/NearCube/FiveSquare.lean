-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FiveData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem five_square {D : Word 5 → Coords 5} {a e : Word 5 → Five}
    (h : ∀ v, shiftPattern (D v) (a v) (e v))
    (hs : ∀ v, (a (flipAt v (a v)) = e v ∧ e (flipAt v (a v)) = a v) ∧
      (a (flipAt v (e v)) = e v ∧ e (flipAt v (e v)) = a v))
    (v w : Word 5) (hw : ∀ i ∉ ({a v, e v} : Finset Five), w i = v i) :
    1/3 ≤ ∑ i ∈ ({a v, e v} : Finset Five), D w i := by
  have heq : ({a v,e v} : Finset Five) = {a w,e w} := by
    have flip (x : Word 5) (i : Five) (hi : i ∈ ({a x,e x} : Finset Five)) :
        ({a x,e x} : Finset Five) = {a (flipAt x i),e (flipAt x i)} := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · rw [(hs x).1.1,(hs x).1.2,Finset.pair_comm]
      · rw [(hs x).2.1,(hs x).2.2,Finset.pair_comm]
    let u := if w (a v) = v (a v) then v else flipAt v (a v)
    have hu : ({a v,e v} : Finset Five) = {a u,e u} := by
      unfold u
      split
      · rfl
      · exact flip v _ (by simp)
    have hu' (l : Five) (hl : l ≠ e v) : w l = u l := by
      by_cases ha : l = a v
      · subst l
        unfold u
        split
        · assumption
        · next ht =>
          simp only [flipAt,Function.update_self]
          cases h1 : w (a v) <;> cases h2 : v (a v) <;> simp_all
      have hh := hw l (by simp [hl,ha])
      unfold u
      split <;> simp [flipAt,ha,hh]
    by_cases he : w (e v) = u (e v)
    · have hh : w = u := funext fun l => by
        by_cases hl : l = e v
        · rwa [hl]
        · exact hu' _ hl
      rwa [hh]
    · have hh : w = flipAt u (e v) := by
        funext l
        by_cases hl : l = e v
        · subst l
          simp only [flipAt,Function.update_self]
          cases h1 : w (e v) <;> cases h2 : u (e v) <;> simp_all
        · simpa [flipAt,hl] using hu' l hl
      rw [hh]
      exact hu.trans (flip u _ (by rw [← hu]; simp))
  rw [heq,Finset.sum_insert (by simpa using (h w).1 : a w ∉ ({e w} : Finset Five)),
    Finset.sum_singleton]
  exact (h w).2.1

end NearCube
