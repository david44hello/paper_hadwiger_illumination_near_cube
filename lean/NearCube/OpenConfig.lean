-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenArrows
public import NearCube.OpenServe

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {A : Finset (Word m)} {F : Set (Euc m)}
  {ρ δ : ℝ} {p q : Fin m} {P : Word m → OpenPlan m} {π : Word m → Fin m}
  {v u c : Word m} {i j k : Fin m} {z : Euc m}

structure Configured {m : ℕ} (A : Finset (Word m)) (F : Set (Euc m)) (ρ δ : ℝ)
    (p q : Fin m) (P : Word m → OpenPlan m) (π : Word m → Fin m) : Prop where
  body : IsConvexBody F
  cube : F ⊆ unitCube m
  edges : meetsOpenEdges F
  dim : 3 ≤ m
  independent : separated 2 A
  missing : A ⊆ absent F
  gap : ∀ v, cubeCorner v ∉ F → ∀ z ∈ F, ∃ i, ρ < edgeGap v z i
  distinct : p ≠ q
  small : 0 < δ ∧ δ ≤ ρ ∧ ρ < 1
  valid : ∀ v, activeStar A F v → (P v).valid p q F v ρ δ
  arrows : goodArrows A F P π

variable (h : Configured A F ρ δ p q P π)

include h

theorem plan_pos (u : Word m) (i : Fin m) : 0 < planWeights A F P π δ u i := by
  unfold planWeights
  split
  · rename_i hs
    exact (h.valid _ hs.choose_spec.1).2.1 i
  change 0 < if i = π u then 1 else δ
  split
  · exact zero_lt_one
  exact h.small.1

theorem plan_heavy (u : Word m) : ∃ i, 1 ≤ planWeights A F P π δ u i := by
  unfold planWeights
  split
  · rename_i hs
    exact ⟨_,(h.valid _ hs.choose_spec.1).2.2.1⟩
  exact ⟨π u,by simp⟩

theorem plan_flip (hs : activeStar A F c) :
    (P c).opposite c = flipAt (flipAt c p) q := by
  unfold OpenPlan.opposite OpenPlan.special
  rcases (h.valid c hs).1 with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [h1,h2]
  rw [h1,h2,flips_commute c h.distinct.symm]

theorem plan_other (hs : activeStar A F c) (hk : k ≠ (P c).second) :
    ¬ chosenLeaf A F P (flipAt ((P c).opposite c) k) := by
  rintro ⟨u,hu,he⟩
  have he' : u = flipAt (flipAt ((P c).opposite c) k) (P u).first := by
    rw [← he,OpenPlan.special,flip_twice]
  have huc : u = c := by
    have hcomm : ∀ (w : Word m) (i j : Fin m), flipAt (flipAt w i) j =
        flipAt (flipAt w j) i := by
      intro w i j
      by_cases hij : i = j
      · rw [hij]
      exact flips_commute w hij
    rw [plan_flip h hs,hcomm _ k] at he'
    rcases (h.valid _ hu).1 with ⟨h1,_⟩ | ⟨h1,_⟩
    · rw [h1,flips_commute c h.distinct,flip_twice] at he'
      exact star_second hs.1 hu.1 he'
    rw [h1,flip_twice] at he'
    exact star_second hs.1 hu.1 he'
  subst u
  have heq := congrFun he k
  cases hval : (P c).special c k <;>
    simp [OpenPlan.opposite,flipAt,hk,hval] at heq

theorem plan_service (hz : z ∈ F) (hv : hasPreference F z v) (hi : flipAt v i ∉ A)
    (hg : planWeights A F P π δ (flipAt v i) i ≤ edgeGap v z i) :
    ∃ u ∉ A, Illuminates F (inwardAt u (planWeights A F P π δ u)) z := by
  have hp : pointsIn (flipAt v i) (inwardAt (flipAt v i) (planWeights A F P π δ (flipAt v i))) :=
    ⟨_,plan_pos h _,rfl⟩
  refine ⟨_,hi,serves_light h.body hz (points_ne (by have := h.dim; omega) hp)
    (serves_neighbor h.cube h.edges (h.cube hz) hv (plan_pos h _) hg ?_)⟩
  obtain ⟨j,hj⟩ := plan_heavy h (flipAt v i)
  refine ⟨j,?_,hj⟩
  rintro rfl
  have hg' : edgeGap v z j ≤ ∑ l, edgeGap v z l :=
    Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  exact ((open_preference h.cube h.edges (h.cube hz) hv).2.1).not_ge
    ((hj.trans hg).trans hg')

end NearCube
