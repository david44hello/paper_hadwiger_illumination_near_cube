-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatPoint
public import NearCube.OpenGap
public import NearCube.SupportCoords

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

def cutTargets (S : Finset (Word m)) (r : Word m → Coords m) : Finset (Euc m) :=
  Finset.univ.image fun p : Word m × Fin m => cutTip S r p.1 p.2

theorem cut_target (S : Finset (Word m)) (r : Word m → Coords m) (v : Word m) (i : Fin m) :
    cutTip S r v i ∈ cutTargets S r :=
  Finset.mem_image.mpr ⟨(v,i),Finset.mem_univ _,rfl⟩

theorem cut_linear_max (hm : 1 ≤ m) (hr : cutRadii S r) (a : Coords m)
    (hx : x ∈ cutBody S r) : ∃ y ∈ cutTargets S r, form a x ≤ form a y := by
  obtain ⟨v,hv⟩ := preferred_vertex a
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => |a j| * r v j) hne
  refine ⟨_,cut_target S r v i,?_⟩
  have he : loss a (cutTip S r v i) = |a i| * (if v ∈ S then r v i else 0) := by
    rw [preferred_loss (cut_tip_mem hr v i).1 hv,Finset.sum_eq_single i]
    · unfold cutTip
      rw [cut_gap v i (by split; exact (hr.1 _ ‹v ∈ S› _).1.le; exact le_rfl)]
    · intro j _ hj
      simp [cutTip,edgeGap,cut_fixed v _ hj]
    simp
  suffices h : loss a (cutTip S r v i) ≤ loss a x by
    rw [loss_eq,loss_eq] at h
    linarith
  rw [he,preferred_loss hx.1 hv]
  split
  · rename_i hs
    have hp := (hr.1 v hs i).1
    apply le_trans (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hp.le) (hx.2 v hs))
    rw [cutValue,Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hp' := (hr.1 v hs j).1
    apply le_trans (mul_le_mul_of_nonneg_right (hi j hj) (div_nonneg
      (show 0 ≤ edgeGap v x j from abs_nonneg _) hp'.le))
    exact le_of_eq (by field_simp)
  rw [mul_zero]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem cut_hull (hm : 1 ≤ m) (hr : cutRadii S r) :
    cutBody S r = convexHull ℝ (cutTargets S r : Set (Euc m)) := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hn
    have hc := (cutTargets S r).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨f,t,hf,ht⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) hc.isClosed hn
    obtain ⟨a,ha⟩ := support_linear_coordinates f.toLinearMap
    have he (z : Euc m) : f z = form a z := by
      change f.toLinearMap z = form a z
      rw [ha,form_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    obtain ⟨y,hy,hle⟩ := cut_linear_max hm hr a hx
    have hh := (hf y (subset_convexHull ℝ _ hy)).trans ht
    rw [he,he] at hh
    exact hle.not_gt hh
  refine convexHull_min ?_ (cut_convex S r)
  intro y hy
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hy
  exact cut_tip_mem hr _ _

theorem cut_polytope (hm : 1 ≤ m) (hr : cutRadii S r) : IsPolytope (cutBody S r) :=
  ⟨_,cut_hull hm hr⟩

theorem cut_extreme (hm : 1 ≤ m) (hr : cutRadii S r) :
    (cutBody S r).extremePoints ℝ ⊆ (cutTargets S r : Set (Euc m)) := by
  rw [cut_hull hm hr]
  exact extremePoints_convexHull_subset

theorem cut_lit (hm : 3 ≤ m) (hr : cutRadii S r) {V : Finset (Euc m)}
    (hl : ∀ v i, ∃ d ∈ V, Illuminates (cutBody S r) d (cutTip S r v i)) :
    illuminationNumber (cutBody S r) ≤ V.card := by
  have hF := cut_body hm hr
  have h : IlluminatesSet (cutBody S r) V (cutBody S r) := by
    apply illuminates_of_illuminates_extremePoints hF
    intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (cut_extreme (by omega) hr hx)
    exact hl p.1 p.2
  exact minLights_le_of_illuminatesSet fun x hx => h x (hF.frontier_subset hx)

end NearCube
