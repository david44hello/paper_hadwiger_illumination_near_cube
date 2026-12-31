-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {a b : Coords m} {v w : Word m}
  {i : Fin m} {A : Finset (Word m)}

theorem open_pair (hz : z ∈ unitCube m) (hv : (∑ i, edgeGap v z i) < 1)
    (hw : (∑ i, edgeGap w z i) < 1) (hne : v ≠ w) :
    ∃ i, w = flipAt v i := by
  have hd (i : Fin m) (hi : v i ≠ w i) : w i = !v i := by
    cases hv : v i <;> cases hw : w i <;> simp_all
  have he (i : Fin m) (hi : v i ≠ w i) : edgeGap v z i + edgeGap w z i = 1 := by
    have hh := gap_flip (v := v) hz i
    simpa only [edgeGap,cubeCorner,flipAt,Function.update_self,hd i hi,
      WithLp.ofLp_toLp] using hh
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  refine ⟨i,?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    simpa [flipAt] using hd i hi
  rw [flipAt,Function.update_of_ne hj]
  by_contra hh
  have hs (u : Word m) : edgeGap u z j + edgeGap u z i ≤ ∑ k, edgeGap u z k := by
    have ht := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({j,i} : Finset (Fin m)))
      (f := edgeGap u z) (fun _ _ _ => abs_nonneg _)
    simpa [hj] using ht
  linarith only [he i hi,he j (Ne.symm hh),hs v,hs w,hv,hw]

end NearCube
