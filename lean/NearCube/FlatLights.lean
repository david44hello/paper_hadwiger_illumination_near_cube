-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatService

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

theorem cut_two_le (hr : cutRadii S r) (hw : w ∈ S) (x : Euc m) (h : i ≠ j) :
    edgeGap w x i + edgeGap w x j ≤ cutValue r w x := by
  have ht := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i,j} : Finset (Fin m)))
    (f := edgeGap w x) (fun _ _ _ => abs_nonneg _)
  exact (show edgeGap w x i + edgeGap w x j ≤ ∑ k, edgeGap w x k by simpa [h] using ht).trans (cut_lower hr hw x)

theorem cut_tight_corner (hr : cutRadii S r) (hw : w ∈ S) (hne : w ≠ v)
    (ht : cutValue r w (cubeCorner v) = 1) :
    ∃ i, w = flipAt v i ∧ r w i = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hg (k : Fin m) (hk : w k ≠ v k) : edgeGap w (cubeCorner v) k = 1 := by
    cases h1 : w k <;> cases h2 : v k <;> simp [edgeGap,cubeCorner,h1,h2] at hk ⊢
  have he : w = flipAt v i := by
    by_contra h
    obtain ⟨j,hj,hj'⟩ := cut_others v w i hne h
    linarith [cut_two_le hr hw (cubeCorner v) hj,hg j hj',hg i hi]
  refine ⟨i,he,?_⟩
  have h := cut_value_bound hr hw (cubeCorner v) i
  rw [ht,hg _ hi,div_le_iff₀ (hr.1 w hw i).1,one_mul] at h
  exact le_antisymm (hr.1 w hw i).2 h

theorem cut_tight_edge (hr : cutRadii S r) (hw : w ∈ S) (hne : w ≠ v)
    (ht : cutValue r w (cutPoint v i t) = 1) (hx : t ∈ Set.Ioo (0:ℝ) 1) :
    w = flipAt v i ∧ r w i = 1-t := by
  have he : w = flipAt v i := by
    by_contra h
    obtain ⟨j,hj,hj'⟩ := cut_others v w i hne h
    have hp : 0 < edgeGap w (cutPoint v i t) i := by
      apply abs_pos.mpr
      apply sub_ne_zero.mpr
      have hh := (cut_on_edge v i hx).1
      cases h1 : w i
      · exact ne_of_gt (by simpa [cubeCorner,h1] using hh.1)
      exact ne_of_lt (by simpa [cubeCorner,h1] using hh.2)
    linarith [cut_two_le hr hw (cutPoint v i t) hj,cut_full_gap hj hj' t]
  refine ⟨he,?_⟩
  subst w
  rw [cut_flip,cut_at_point _ _ _ (sub_nonneg.mpr hx.2.le),
    div_eq_iff (hr.1 _ hw i).1.ne',one_mul] at ht
  exact ht.symm

theorem cut_light_corner (hm : 1 ≤ m) (hr : cutRadii S r) (hv : v ∉ S)
    (ha : ∀ i, 0 < a i)
    (h : ∀ i, flipAt v i ∈ S → r (flipAt v i) i = 1 → cutRow r v a i) :
    Illuminates (cutBody S r) (inwardAt v a) (cubeCorner v) := by
  refine cut_service hm hr ((cut_corner hr v).mpr hv) ha (agrees_corner v) ?_
  intro w hw hn ht
  obtain ⟨i,rfl,hi⟩ := cut_tight_corner hr hw hn ht
  exact ⟨i,rfl,h i hw hi⟩

theorem cut_light_edge (hm : 1 ≤ m) (hr : cutRadii S r) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hx : cutPoint v i t ∈ cutBody S r) (ha : ∀ i, 0 < a i)
    (h : flipAt v i ∈ S → r (flipAt v i) i = 1-t → cutRow r v a i) :
    Illuminates (cutBody S r) (inwardAt v a) (cutPoint v i t) := by
  refine cut_service hm hr hx ha (agrees_point v i ht) ?_
  intro w hw hn ht'
  obtain ⟨rfl,hi⟩ := cut_tight_edge hr hw hn ht' ht
  exact ⟨i,rfl,h hw hi⟩

theorem cut_light_other (hm : 1 ≤ m) (hr : cutRadii S r) (hv : v ∈ S)
    (hshort : r v i < 1) (ha : ∀ i, 0 < a i) (h : cutRow r (flipAt v i) a i) :
    Illuminates (cutBody S r) (inwardAt (flipAt v i) a) (cutTip S r v i) := by
  have hx := cut_tip_mem hr v i
  rw [cutTip,if_pos hv,cut_flip] at hx ⊢
  exact cut_light_edge hm hr ⟨sub_pos.mpr hshort,by linarith [(hr.1 v hv i).1]⟩ hx ha
    (fun _ _ => h)

end NearCube
