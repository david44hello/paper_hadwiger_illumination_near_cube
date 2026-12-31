-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FiveFar
public import NearCube.TrialPass

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private theorem one_flip {w v : Word 5} {i : Five} (hi : v i ≠ w i)
    (he : ∀ l, l ≠ i → v l = w l) : v = flipAt w i := by
  funext l
  by_cases hl : l = i
  · subst l
    simp only [flipAt,Function.update_self]
    cases hv : v i <;> cases hw : w i <;> simp_all
  · simp [flipAt,hl,he l hl]

theorem five_shift {D : Word 5 → Coords 5} (h : trialWeights D)
    (ht : tightWeights D 2) (hh : trialHits D 2)
    (w : Word 5) (i j : Five) (hij : i ≠ j) : 1 ≤ shiftServed D w i j := by
  let t := fun l => if w l then (2/3:ℝ) else 1/3
  have hg : ∀ l, t l ∈ trialGrid := by
    intro l
    unfold t
    split <;> simp [trialGrid]
  obtain ⟨v,hv,hc⟩ := hh {i,j} (by simp [hij]) w t hg
  have hfix (l) (hli : l ≠ i) (hlj : l ≠ j) : v l = w l :=
    agrees_on hv (by simp [trialPoint,hli,hlj])
  let c := fun l => if v l = w l then (3/2:ℝ) else 3
  have hcoef (l : Five) : 0 ≤ c l ∧ c l * (if v l then t l else 1-t l) ≤ 1 := by
    cases h1 : w l <;> cases h2 : v l <;> norm_num [c,t,h1,h2]
  have he := hc c (fun l _ => hcoef l)
  simp only [Finset.sum_insert (by simpa using hij : i ∉ ({j} : Finset Five)),
    Finset.sum_singleton,c] at he
  unfold shiftServed
  by_cases hi : v i = w i
  · rw [if_pos hi] at he
    by_cases hj : v j = w j
    · rw [if_pos hj] at he
      have hvw : v = w := by
        funext l
        by_cases hl : l = i
        · rwa [hl]
        by_cases hl' : l = j
        · rwa [hl']
        exact hfix l hl hl'
      rw [hvw] at he
      have hn : nearTest (D w i) (D w j) = 1 := if_pos (by linarith)
      omega
    · rw [if_neg hj] at he
      have hvw : v = flipAt w j := one_flip hj (by
        intro l hl
        by_cases hl' : l = i
        · rwa [hl']
        exact hfix l hl' hl)
      rw [hvw] at he
      have hn : mixedTest (D (flipAt w j) j) (D (flipAt w j) i) = 1 := if_pos (by linarith)
      omega
  · rw [if_neg hi] at he
    by_cases hj : v j = w j
    · rw [if_pos hj] at he
      have hvw : v = flipAt w i := one_flip hi (by
        intro l hl
        by_cases hl' : l = j
        · rwa [hl']
        exact hfix l hl hl')
      rw [hvw] at he
      have hn : mixedTest (D (flipAt w i) i) (D (flipAt w i) j) = 1 := if_pos (by linarith)
      omega
    · rw [if_neg hj] at he
      linarith [five_far h ht v i j hij]

end NearCube
