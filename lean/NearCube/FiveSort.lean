-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FiveData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem five_sort {f : Coords 5} (hf : fiveWeights f) :
    ∃ σ : Equiv.Perm Five, sortedFive (f (σ 0)) (f (σ 1)) (f (σ 2)) (f (σ 3)) (f (σ 4)) := by
  let σ := Tuple.sort f
  have ht : Monotone (f ∘ σ) := Tuple.monotone_sort _
  refine ⟨σ,hf.1 _,ht (by decide : (0:Five) ≤ 1),ht (by decide : (1:Five) ≤ 2),
    ht (by decide : (2:Five) ≤ 3),ht (by decide : (3:Five) ≤ 4),
    hf.2.2 _ _ (σ.injective.ne (by decide : (3:Five) ≠ 4)),?_⟩
  have he : (∑ i, f (σ i)) = 1 := (Equiv.sum_comp σ f).trans hf.2.1
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,add_zero] at he
  simpa [add_assoc] using he

end NearCube
