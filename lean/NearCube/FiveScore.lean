-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FiveData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem five_score {f : Coords 5} (σ : Equiv.Perm Five)
    (hs : sortedFive (f (σ 0)) (f (σ 1)) (f (σ 2)) (f (σ 3)) (f (σ 4))) :
    shiftScore f = 2*(nearTen (f (σ 0)) (f (σ 1)) (f (σ 2)) (f (σ 3)) (f (σ 4)) +
      mixFive (f (σ 0)) (f (σ 1)) (f (σ 2)) (f (σ 3)) (f (σ 4))) := by
  have sumFive (g : Five → ℕ) : (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 := by
    simp [Five,Fin.sum_univ_succ,add_assoc]
  let R := fun i j => if i = j then 0 else nearTest (f i) (f j) + 2 * mixedTest (f i) (f j)
  have he : shiftScore f = ∑ i, ∑ j, R (σ i) (σ j) := by
    change (∑ i, ∑ j, R i j) = _
    rw [← Equiv.sum_comp σ (fun i => ∑ j, R i j)]
    exact Finset.sum_congr rfl (fun i _ => (Equiv.sum_comp σ (R (σ i))).symm)
  rw [he]
  rcases hs with ⟨ha,hab,hbc,hcd,hde,hpair,ht⟩
  have h1 : 2 ≤ 8*f (σ 1) + 5*f (σ 2) := by linarith
  have h2 : 2 ≤ 8*f (σ 2) + 5*f (σ 0) := by linarith
  have h12 : mixedTest (f (σ 1)) (f (σ 2)) = 0 := if_neg (by linarith)
  have h13 : mixedTest (f (σ 1)) (f (σ 3)) = 0 := if_neg (by linarith)
  have h14 : mixedTest (f (σ 1)) (f (σ 4)) = 0 := if_neg (by linarith)
  have h20 : mixedTest (f (σ 2)) (f (σ 0)) = 0 := if_neg (by linarith)
  have h21 : mixedTest (f (σ 2)) (f (σ 1)) = 0 := if_neg (by linarith)
  have h23 : mixedTest (f (σ 2)) (f (σ 3)) = 0 := if_neg (by linarith)
  have h24 : mixedTest (f (σ 2)) (f (σ 4)) = 0 := if_neg (by linarith)
  have h30 : mixedTest (f (σ 3)) (f (σ 0)) = 0 := if_neg (by linarith)
  have h31 : mixedTest (f (σ 3)) (f (σ 1)) = 0 := if_neg (by linarith)
  have h32 : mixedTest (f (σ 3)) (f (σ 2)) = 0 := if_neg (by linarith)
  have h34 : mixedTest (f (σ 3)) (f (σ 4)) = 0 := if_neg (by linarith)
  have h40 : mixedTest (f (σ 4)) (f (σ 0)) = 0 := if_neg (by linarith)
  have h41 : mixedTest (f (σ 4)) (f (σ 1)) = 0 := if_neg (by linarith)
  have h42 : mixedTest (f (σ 4)) (f (σ 2)) = 0 := if_neg (by linarith)
  have h43 : mixedTest (f (σ 4)) (f (σ 3)) = 0 := if_neg (by linarith)
  simp only [sumFive,R,σ.injective.eq_iff]
  norm_num [Five]
  unfold nearTen mixFive
  rw [near_symm (f (σ 1)) (f (σ 0)),
    near_symm (f (σ 2)) (f (σ 0)),
    near_symm (f (σ 2)) (f (σ 1)),
    near_symm (f (σ 3)) (f (σ 0)),
    near_symm (f (σ 3)) (f (σ 1)),
    near_symm (f (σ 3)) (f (σ 2)),
    near_symm (f (σ 4)) (f (σ 0)),
    near_symm (f (σ 4)) (f (σ 1)),
    near_symm (f (σ 4)) (f (σ 2)),
    near_symm (f (σ 4)) (f (σ 3))]
  omega

end NearCube
