-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingBudget
public import NearCube.OppositeScale

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {f g : Word m → Fin m}

variable {y : Euc m} {E : Fin m → ℝ} {δ ε : ℝ} {S : Finset (Fin m)}

def middleError (y : Euc m) (i : Fin m) := 1/2 - endpointDist (y i)

theorem order_smallest (E : Fin m → ℝ) (hq : q ≤ H.card) :
    ∃ S ⊆ H, S.card = q ∧ ∀ i ∈ S, ∀ j ∈ H, j ∉ S → E i ≤ E j := by
  induction q with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ q ih =>
    obtain ⟨S,hs,hc,ht⟩ := ih (by omega)
    have hne : (H \ S).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset hs]; omega)
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (H \ S) E hne
    obtain ⟨hi1,hi2⟩ := Finset.mem_sdiff.mp hi
    refine ⟨insert i S,Finset.insert_subset hi1 hs,by rw [Finset.card_insert_of_notMem hi2,hc],?_⟩
    intro j hj l hl hn
    have hl' : l ∉ S := fun h => hn (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · exact hmin l (Finset.mem_sdiff.mpr ⟨hl,hl'⟩)
    exact ht j hj' l hl hl'

theorem middle_select (hH : H.card = k) (hq : 1 ≤ q) (hq' : q ≤ k)
    (hE : ∑ i ∈ H, middleError y i ≤ 1/2+ε) :
    ∃ S ⊆ H, S.card = q ∧ ∃ δ : ℝ, 0 ≤ δ ∧
      (∀ i ∈ S, middleError y i ≤ δ) ∧ (∀ i ∈ H, i ∉ S → δ ≤ middleError y i) ∧
      (((k-q+1:ℕ):ℝ))*δ ≤ 1/2+ε := by
  obtain ⟨S,hs,hc,ht⟩ := order_smallest (middleError y) (H := H) (q := q) (by omega)
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S (middleError y)
    (Finset.card_pos.mp (by omega))
  refine ⟨S,hs,hc,_,sub_nonneg.mpr (endpoint_half _),hmax,ht i hi,?_⟩
  let R := insert i (H \ S)
  have hR : R ⊆ H := Finset.insert_subset (hs hi) Finset.sdiff_subset
  have hn : i ∉ H \ S := fun h => (Finset.mem_sdiff.mp h).2 hi
  have hr : R.card = k-q+1 := by
    rw [show R = insert i (H \ S) from rfl,Finset.card_insert_of_notMem hn,Finset.card_sdiff_of_subset hs,hH,hc]
  have he (j) (hj : j ∈ R) : middleError y i ≤ middleError y j := by
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_rfl
    exact ht _ hi _ (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
  have h := Finset.sum_le_sum he
  rw [Finset.sum_const,nsmul_eq_mul,hr] at h
  exact h.trans ((Finset.sum_le_sum_of_subset_of_nonneg hR
    (fun j _ _ => sub_nonneg.mpr (endpoint_half (y j)))).trans hE)

end NearCube
