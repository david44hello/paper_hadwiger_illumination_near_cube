-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatPlane

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

theorem cut_zero (v : Word m) (i : Fin m) : cutPoint v i 0 = cubeCorner v := by
  ext k
  by_cases hk : k = i <;> simp [cutPoint,hk,cubeCorner]

theorem cut_flip (v : Word m) (i : Fin m) (t : ℝ) :
    cutPoint v i t = cutPoint (flipAt v i) i (1-t) := by
  ext k
  by_cases hk : k = i
  · subst k; cases h : v i <;> simp [cutPoint,flipAt,h]
  simp [cutPoint,flipAt,hk,cubeCorner]

theorem cut_fixed (v : Word m) (t : ℝ) (h : j ≠ i) :
    cutPoint v i t j = cubeCorner v j := by simp [cutPoint,h]

theorem cut_gap (v : Word m) (i : Fin m) (ht : 0 ≤ t) :
    edgeGap v (cutPoint v i t) i = t := by
  cases h : v i <;> simp [edgeGap,cutPoint,cubeCorner,h,abs_of_nonneg ht]

theorem cut_on_edge (v : Word m) (i : Fin m) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    edgePoint v i (cutPoint v i t) := by
  refine ⟨?_,fun k hk => cut_fixed v t hk⟩
  cases h : v i <;> simp [cutPoint,h] <;> constructor <;> linarith [ht.1,ht.2]

theorem cut_in_cube (v : Word m) (i : Fin m) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    cutPoint v i t ∈ unitCube m := by
  intro k
  by_cases hk : k = i
  · subst k; cases h : v i <;> simp [cutPoint,h] <;> constructor <;> linarith [ht.1,ht.2]
  rw [cut_fixed _ _ hk]
  exact cubeCorner_mem_unitCube v k

theorem cut_at_point (r : Word m → Coords m) (v : Word m) (i : Fin m) (ht : 0 ≤ t) :
    cutValue r v (cutPoint v i t) = t / r v i := by
  unfold cutValue
  rw [Finset.sum_eq_single i,cut_gap v i ht]
  · intro j _ hj
    simp [edgeGap,cut_fixed v t hj]
  simp

theorem cut_value_bound (hr : cutRadii S r) (hv : v ∈ S) (x : Euc m) (i : Fin m) :
    edgeGap v x i / r v i ≤ cutValue r v x :=
  Finset.single_le_sum (f := fun k => edgeGap v x k / r v k)
    (fun k _ => div_nonneg (abs_nonneg _) (hr.1 v hv k).1.le) (Finset.mem_univ i)

theorem cut_corner (hr : cutRadii S r) (v : Word m) :
    cubeCorner v ∈ cutBody S r ↔ v ∉ S := by
  constructor
  · intro hx hv
    have h := hx.2 v hv
    norm_num [cutValue,edgeGap] at h
  intro hn
  refine ⟨cubeCorner_mem_unitCube v,fun w hw => ?_⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show v ≠ w from fun h => hn (h.symm ▸ hw))
  have hg : edgeGap w (cubeCorner v) i = 1 := by
    cases h : v i <;> cases h' : w i <;> simp [edgeGap,cubeCorner,h,h'] at hi ⊢
  apply le_trans _ (cut_value_bound hr hw _ i)
  rw [hg,le_div_iff₀ (hr.1 w hw i).1,one_mul]
  exact (hr.1 w hw i).2

theorem cut_absent (hr : cutRadii S r) : absent (cutBody S r) = S := by
  ext v; simp [absent,cut_corner hr]

theorem cut_others (v w : Word m) (i : Fin m) (hne : w ≠ v) (hne' : w ≠ flipAt v i) :
    ∃ k, k ≠ i ∧ w k ≠ v k := by
  by_contra! h
  by_cases hi : w i = v i
  · exact hne (funext fun k => if hk : k = i then hk.symm ▸ hi else h k hk)
  apply hne'
  funext k
  by_cases hk : k = i
  · subst k; cases h1 : w i <;> cases h2 : v i <;> simp [flipAt,h1,h2] at hi ⊢
  simp [flipAt,hk,h k hk]

theorem cut_full_gap (h : j ≠ i) (hne : w j ≠ v j) (t : ℝ) :
    edgeGap w (cutPoint v i t) j = 1 := by
  rw [edgeGap,cut_fixed _ _ h]
  cases h1 : w j <;> cases h2 : v j <;> simp [cubeCorner,h1,h2] at hne ⊢

theorem cut_segment (hr : cutRadii S r) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ S → r v i ≤ t) (hw : flipAt v i ∈ S → r (flipAt v i) i ≤ 1-t) :
    cutPoint v i t ∈ cutBody S r := by
  refine ⟨cut_in_cube v i ht,fun w h => ?_⟩
  by_cases h1 : w = v
  · subst w; rw [cut_at_point _ _ _ ht.1,le_div_iff₀ (hr.1 v h i).1,one_mul]; exact hv h
  by_cases h2 : w = flipAt v i
  · subst w
    rw [cut_flip,cut_at_point _ _ _ (sub_nonneg.mpr ht.2),le_div_iff₀ (hr.1 _ h i).1,one_mul]
    exact hw h
  obtain ⟨j,hj,hne⟩ := cut_others v w i h1 h2
  apply le_trans _ (cut_value_bound hr h _ j)
  rw [cut_full_gap hj hne,le_div_iff₀ (hr.1 _ h j).1,one_mul]
  exact (hr.1 _ h j).2

theorem cut_tip_mem (hr : cutRadii S r) (v : Word m) (i : Fin m) :
    cutTip S r v i ∈ cutBody S r := by
  unfold cutTip
  split
  · rename_i hv
    exact cut_segment hr ⟨(hr.1 v hv i).1.le,(hr.1 v hv i).2⟩ (fun _ => le_rfl)
      fun hw => by linarith [hr.2 v hv i hw]
  rename_i hn
  rw [cut_zero,cut_corner hr]
  exact hn

end NearCube
