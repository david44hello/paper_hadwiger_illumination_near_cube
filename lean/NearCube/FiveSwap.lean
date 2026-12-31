-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FiveData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem five_swap {D : Word 5 → Coords 5} {a e : Word 5 → Five}
    (h : ∀ v, shiftPattern (D v) (a v) (e v))
    (hc : ∀ v i j, i ≠ j → shiftServed D v i j = 1) :
    ∀ v, (a (flipAt v (a v)) = e v ∧ e (flipAt v (a v)) = a v) ∧
      (a (flipAt v (e v)) = e v ∧ e (flipAt v (e v)) = a v) := by
  let g := fun v => flipAt v (a v)
  have h1 (v : Word 5) : a (g v) = e v ∧ e (g v) = a v := by
    have hp := (h (g v)).2.2.2 (a v) (e v) (h v).1
    have hf : flipAt (g v) (a v) = v := flip_twice _ _
    have hh : ∀ b, b ≠ a v → b ≠ e v → nearTest (D (g v) (a v)) (D (g v) b) = 0 := by
      intro b hb hb'
      have he := hc (g v) (a v) b hb.symm
      unfold shiftServed at he
      rw [hf,(h v).2.2.1 b hb hb'] at he
      omega
    exact ⟨(hp hh).2.symm,(hp hh).1.symm⟩
  have hi : Function.LeftInverse (fun v => flipAt v (e v)) g := by
    intro v
    change flipAt (g v) (e (g v)) = v
    rw [(h1 v).2]
    exact flip_twice _ _
  have hs := Finite.surjective_of_injective hi.injective
  intro v
  refine ⟨h1 v,?_⟩
  obtain ⟨w,rfl⟩ := hs v
  change a (flipAt (g w) (e (g w))) = e (g w) ∧ e (flipAt (g w) (e (g w))) = a (g w)
  rw [show flipAt (g w) (e (g w)) = w from hi w]
  exact ⟨(h1 w).2.symm,(h1 w).1.symm⟩

end NearCube
