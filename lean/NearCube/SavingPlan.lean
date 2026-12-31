-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingBudget

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

variable {t ε γ ρ : ℝ} {F Z : Set (Euc m)}

/-- On a difficult face only full choices from the unreserved set are used.
Otherwise all choices retain a definite excess in the depth sum. -/
def reservedPlan (k s : ℕ) (D : Finset (Word m)) : Prop :=
  ∃ (f : Word m → Finset (Fin m)) (ε γ : ℝ), 0 < ε ∧ ε ≤ 1/2 ∧ 0 < γ ∧
    (∀ v, (f v).card ≤ s) ∧
    ∀ y ∈ unitCube m, ∀ H : Finset (Fin m), H.card = k →
      (∀ i ∉ H, y i = 0 ∨ y i = 1) →
      (∀ A : Finset (Fin m), A.card ≤ s → (k:ℝ) + γ ≤ freeDepth y A) ∨
        ∃ v ∉ D ∪ neighborsOf D, ∃ t : ℝ, 0 < t ∧ y + t • light v (f v) ε ∈ kernelRegion m k

theorem reserved_finite (hk : 1 ≤ k) (hc : shorteningCondition m k s) (hd : separated 5 D) :
    reservedPlan k s D := by
  have hm : 1 ≤ m := by have := hc.1; omega
  obtain ⟨he,he',_⟩ := short_eta hm
  obtain ⟨f,hf,hg⟩ := finite_assignment hk hc hd
  refine ⟨f,shortEta m,1/4,he,he'.le,by norm_num,fun v => (hf v).le,?_⟩
  intro y hy H hH hbin
  by_cases h : m-2*k-s ≤ (activeCoords y (shortEta m)).card
  · obtain ⟨v,hv,hv'⟩ := hg y hy ((active_size hbin he).trans_eq hH) h
    exact Or.inr ⟨v,hv,1/2-shortEta m,sub_pos.mpr he',hv'⟩
  exact Or.inl fun A ha => depth_sparse hm (by omega) hy

theorem reserved_small (hd : separated 5 D) (w : Word m) : (flipsInto w D).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  exact short_neighbor hd w i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

theorem short_nonzero (hk : 1 ≤ k) (hm : m ≤ 3*k)
    (hc : shorteningCondition m k s) : 1 ≤ s := by
  have hq := hc.1
  obtain ⟨H,_,hH⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset (Fin m)).card by simp; omega)
  have hh := short_min_size (H := H) (by omega) (by omega : s ≤ m)
    (hc.2 H.card (by omega) (by omega))
  omega

end NearCube
