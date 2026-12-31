-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenFiber
public import NearCube.SavingFallback

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {v u c : Word m}
  {i j : Fin m} {a : Coords m} {δ : ℝ}

theorem closed_edge (hF : F ∈ faceFamily m 1) (v : Word m) (i : Fin m) :
    ∃ x ∈ F, ∀ j, j ≠ i → x j = cubeCorner v j := by
  obtain ⟨x,hx,hh⟩ := hF.2.2.2 {i} (Finset.card_singleton _) v
  exact ⟨x,hx,fun j hj => hh j (by simpa using hj)⟩

theorem closed_loss (hF : F ∈ faceFamily m 1) (hb : below F z a)
    (hp : prefers a v) (hl : 0 < loss a z) (i : Fin m) :
    loss a z ≤ |a i| ∧ (loss a z = |a i| → cubeCorner (flipAt v i) ∈ F) := by
  obtain ⟨x,hx,he⟩ := closed_edge hF v i
  have hz := hF.2.2.1 hx
  have h1 : loss a x = |a i| * edgeGap v x i := by
    rw [preferred_loss hz hp,Finset.sum_eq_single i]
    · intro j _ hji
      simp [edgeGap,he j hji]
    simp
  have h2 : loss a z ≤ |a i| * edgeGap v x i := by
    rw [← h1,loss_eq,loss_eq]
    exact sub_le_sub_left (hb x hx) _
  have h3 : edgeGap v x i ≤ 1 := by
    have h4 : 0 ≤ edgeGap (flipAt v i) x i := abs_nonneg _
    linarith [gap_flip (v := v) hz i]
  refine ⟨h2.trans (mul_le_of_le_one_right (abs_nonneg _) h3),?_⟩
  intro heq
  have hp' : 0 < |a i| := hl.trans_eq heq
  have h4 : 1 ≤ edgeGap v x i := le_of_mul_le_mul_left (by rw [mul_one]; exact heq.ge.trans h2) hp'
  have h5 : edgeGap (flipAt v i) x i = 0 := by linarith [gap_flip (v := v) hz i]
  have hx' : x = cubeCorner (flipAt v i) := by
    ext j
    by_cases hj : j = i
    · subst j
      exact sub_eq_zero.mp (abs_eq_zero.mp h5)
    simp [he j hj,cubeCorner,flipAt,hj]
  rwa [← hx']

theorem closed_absent (ho : F ⊆ unitCube m) (hv : hasPreference F z v) :
    cubeCorner v ∉ F := by
  obtain ⟨a,hb,hl,hp⟩ := hv
  intro hx
  have h0 : loss a (cubeCorner v) = 0 := by
    rw [preferred_loss (ho hx) hp]
    simp [edgeGap]
  rw [loss_eq] at hl h0
  linarith [hb _ hx]

end NearCube
