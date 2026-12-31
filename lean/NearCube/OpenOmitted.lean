-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenConfig

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {A : Finset (Word m)} {F : Set (Euc m)}
  {ρ δ : ℝ} {p q : Fin m} {P : Word m → OpenPlan m} {π : Word m → Fin m}
  {v u c : Word m} {i j k : Fin m} {z : Euc m}

variable (h : Configured A F ρ δ p q P π)

include h

theorem plan_tiny (hu : u ∉ A) (hi : flipAt u i ∈ A) (hl : ¬ chosenLeaf A F P u) :
    planWeights A F P π δ u i = δ := by
  have hne : i ≠ π u := by
    rintro rfl
    exact h.arrows.1 u hu hi
  simp [planWeights,hl,hne]

theorem plan_opposite (hz : z ∈ F) (hc : activeStar A F c)
    (hv : hasPreference F z ((P c).opposite c)) (ha : (P c).opposite c ∈ A) :
    ∃ u ∉ A, Illuminates F (inwardAt u (planWeights A F P π δ u)) z := by
  by_cases hclose : ∀ k, k ≠ (P c).second → edgeGap ((P c).opposite c) z k ≤ δ
  · refine ⟨(P c).special c,(hc.1.2 _).1,?_⟩
    rw [plan_special hc]
    exact (h.valid _ hc).2.2.2.2.2.2 z hz hclose
  push Not at hclose
  obtain ⟨k,hk,hg⟩ := hclose
  have hret := independent_flip h.independent ha k
  apply plan_service h hz hv hret
  rw [plan_tiny h hret (i := k) (by rw [flip_twice]; exact ha) (plan_other h hc hk)]
  exact hg.le

theorem plan_omitted (hz : z ∈ F) (hv : hasPreference F z v) (ha : v ∈ A) :
    ∃ u ∉ A, Illuminates F (inwardAt u (planWeights A F P π δ u)) z := by
  obtain ⟨i,hi⟩ := h.gap v (Finset.mem_filter.mp (h.missing ha)).2 z hz
  have hret := independent_flip h.independent ha i
  by_cases hch : chosenLeaf A F P (flipAt v i)
  · obtain ⟨c,hc,he⟩ := hch
    have he' : flipAt ((P c).special c) i = v := by rw [he,flip_twice]
    have hi₁ : i ≠ (P c).first := by
      intro heq
      rw [OpenPlan.special,heq,flip_twice] at he'
      exact hc.1.1 (he'.symm ▸ ha)
    by_cases hi₂ : i = (P c).second
    · have hv' : (P c).opposite c = v := by rw [OpenPlan.opposite,← hi₂,he']
      exact plan_opposite h hz hc (hv'.symm ▸ hv) (hv'.symm ▸ ha)
    apply plan_service h hz hv hret
    rw [← he,plan_special hc]
    exact ((h.valid _ hc).2.2.2.2.1 _ hi₁ hi₂).trans hi.le
  apply plan_service h hz hv hret
  rw [plan_tiny h hret (i := i) (by rw [flip_twice]; exact ha) hch]
  exact h.small.2.1.trans hi.le

end NearCube
