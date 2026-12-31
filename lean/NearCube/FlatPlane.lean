-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatData
public import NearCube.FaceLift

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

theorem cut_plane (r : Word m → Coords m) (v : Word m) (hx : x ∈ unitCube m) :
    cutValue r v x = form (cutNormal r v) (cubeCorner v) - form (cutNormal r v) x := by
  rw [form_apply,form_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : v i <;>
    simp [edgeGap,cutNormal,cubeCorner,trialSign,h,abs_of_nonneg (hx i).1,
      abs_of_nonpos (sub_nonpos.mpr (hx i).2)] <;> ring

theorem cut_continuous (r : Word m → Coords m) (v : Word m) :
    Continuous (cutValue r v) := by
  unfold cutValue edgeGap
  fun_prop

theorem cut_compact (S : Finset (Word m)) (r : Word m → Coords m) :
    IsCompact (cutBody S r) := by
  have h : cutBody S r = unitCube m ∩ (⋂ v ∈ S, {x | 1 ≤ cutValue r v x}) := by
    ext x; simp [cutBody]
  rw [h]
  exact (witness_unitCube_isConvexBody m).1.isCompact.inter_right
    (isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le continuous_const (cut_continuous r v))

theorem cut_convex (S : Finset (Word m)) (r : Word m → Coords m) :
    Convex ℝ (cutBody S r) := by
  intro x hx y hy a b ha hb hab
  have hc := (witness_unitCube_isConvexBody m).1.convex hx.1 hy.1 ha hb hab
  refine ⟨hc,fun v hv => ?_⟩
  have he : cutValue r v (a • x + b • y) = a * cutValue r v x + b * cutValue r v y := by
    rw [cut_plane r v hc,cut_plane r v hx.1,cut_plane r v hy.1,map_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul]
    linear_combination -form (cutNormal r v) (cubeCorner v) * hab
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left (hx.2 v hv) ha,mul_le_mul_of_nonneg_left (hy.2 v hv) hb]

theorem cut_inside (hx : ∀ i, x i ∈ Set.Ioo (0:ℝ) 1)
    (hs : ∀ v ∈ S, 1 < cutValue r v x) : x ∈ interior (cutBody S r) := by
  let U := (⋂ i : Fin m, {z : Euc m | z i ∈ Set.Ioo (0:ℝ) 1}) ∩
    (⋂ v ∈ S, {z | 1 < cutValue r v z})
  have hU : IsOpen U :=
    (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
      (show Continuous (fun z : Euc m => z i) by fun_prop)).inter
      (isOpen_biInter_finset fun v _ => isOpen_lt continuous_const (cut_continuous r v))
  refine mem_interior.mpr ⟨U,?_,hU,⟨mem_iInter.mpr hx,mem_iInter₂.mpr hs⟩⟩
  exact fun z hz => ⟨fun i => Set.Ioo_subset_Icc_self (mem_iInter.mp hz.1 i),
    fun v hv => le_of_lt (mem_iInter₂.mp hz.2 v hv)⟩

theorem cut_lower (hr : cutRadii S r) (hv : v ∈ S) (x : Euc m) :
    (∑ i, edgeGap v x i) ≤ cutValue r v x := by
  refine Finset.sum_le_sum fun i _ => ?_
  exact le_div_self (abs_nonneg _) (hr.1 _ hv i).1 (hr.1 _ hv i).2

theorem cut_body (hm : 3 ≤ m) (hr : cutRadii S r) : IsConvexBody (cutBody S r) := by
  refine ⟨cut_convex _ _,cut_compact _ _,mid m,cut_inside (mid_mem (k := 1) (by omega)).1 ?_⟩
  intro v hv
  have he (i : Fin m) : edgeGap v (mid m) i = 1/2 := by
    cases h : v i <;> norm_num [edgeGap,cubeCorner,h,mid]
  apply lt_of_lt_of_le _ (cut_lower hr hv _)
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h : (3:ℝ) ≤ m := by exact_mod_cast hm
  linarith

end NearCube
