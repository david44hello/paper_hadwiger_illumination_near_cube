-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FiveData
public import NearCube.LayerMarkov

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem five_weights {D : Word 5 → Coords 5} (h : trialWeights D) (ht : tightWeights D 2)
    (v : Word 5) : fiveWeights (D v) := by
  refine ⟨h.1 v,h.2 v,?_⟩
  intro i j hij
  simpa [hij] using ht v {i,j} (by simp [hij])

theorem five_far {D : Word 5 → Coords 5} (h : trialWeights D) (ht : tightWeights D 2)
    (v : Word 5) (i j : Five) (hij : i ≠ j) : 1/4 < D v i + D v j := by
  let H : Finset Five := {i,j}
  let O := Hᶜ
  have hc : O.card = 3 := by simp [O,H,Finset.card_compl,hij,Five]
  have hn : (O.powersetCard 2).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_powersetCard,hc]
    exact Nat.choose_pos (by decide))
  have hh : (∑ A ∈ O.powersetCard 2, ∑ i ∈ A, D v i) <
      ∑ _A ∈ O.powersetCard 2, (1/2:ℝ) :=
    Finset.sum_lt_sum_of_nonempty hn fun A hA => ht v A (Finset.mem_powersetCard.mp hA).2
  have ha := layer_total O 2 (D v)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,hc] at hh
  rw [Finset.card_powersetCard,hc] at ha
  have hb : D v i + D v j + (∑ i ∈ O, D v i) = 1 := by
    have he := Finset.sum_add_sum_compl H (D v)
    rw [h.2] at he
    simpa only [H,Finset.sum_insert (by simpa using hij : i ∉ ({j} : Finset Five)),
      Finset.sum_singleton] using he
  norm_num [Nat.choose] at hh ha
  linarith

end NearCube
