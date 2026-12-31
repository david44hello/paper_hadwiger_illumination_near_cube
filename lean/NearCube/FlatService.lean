-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatPoint
public import NearCube.OpenServe
public import NearCube.TrialAgrees

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

theorem cut_normal_ne (hr : cutRadii S r) (hv : v ∈ S) (i : Fin m) :
    cutNormal r v ≠ 0 := by
  intro he
  have hi := congrFun he i
  have h := (hr.1 _ hv i).1.ne'
  cases hw : v i <;> simp [cutNormal,trialSign,hw,h] at hi

theorem cut_normal_prefers (hr : cutRadii S r) (hv : v ∈ S) :
    prefers (cutNormal r v) v := by
  intro i
  have hi := (hr.1 _ hv i).1
  cases h : v i <;> simp [cutNormal,trialSign,h,abs_div,abs_of_pos hi,neg_div]

theorem cut_cross (r : Word m → Coords m) (v : Word m) (i : Fin m) (a : Coords m) :
    form (cutNormal r (flipAt v i)) (inwardAt v a) < 0 ↔ cutRow r v a i := by
  rw [form_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have he : cutNormal r (flipAt v i) i * inwardAt v a i = a i / r (flipAt v i) i := by
    change -trialSign (flipAt v i) i / _ * (trialSign v i * _) = _
    have h : trialSign (flipAt v i) i = -trialSign v i := by
      cases h : v i <;> simp [trialSign,flipAt,h]
    rw [h]
    cases hv : v i <;> simp [trialSign,hv] <;> ring
  rw [he]
  have he' : (∑ j ∈ Finset.univ.erase i, cutNormal r (flipAt v i) j * inwardAt v a j) =
      -(∑ j ∈ Finset.univ.erase i, a j / r (flipAt v i) j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    change -trialSign (flipAt v i) j / _ * (trialSign v j * _) = _
    have h : trialSign (flipAt v i) j = trialSign v j := by
      simp [trialSign,flipAt,(Finset.mem_erase.mp hj).1]
    rw [h]
    cases hv : v j <;> simp [trialSign,hv] <;> ring
  rw [he',← sub_eq_add_neg,sub_neg]
  rfl

theorem cut_strict (hr : cutRadii S r) (hv : v ∈ S) (i : Fin m)
    (hx : x ∈ cutBody S r) (ht : cutValue r v x = 1)
    (hl : Illuminates (cutBody S r) d x) : form (cutNormal r v) d < 0 := by
  refine trial_strict (cut_normal_ne hr hv i) ?_ hl
  intro y hy
  have h := hy.2 v hv
  rw [cut_plane _ _ hx.1] at ht
  rw [cut_plane _ _ hy.1] at h
  linarith

theorem cut_sign (ha : ∀ i, 0 < a i) (v : Word m) :
    trialWord (inwardAt v a) = v := by
  funext j
  have h := ha j
  cases h' : v j <;> simp [trialWord,inwardAt,trialSign,h',h,h.not_gt]

theorem agrees_corner (v : Word m) : trialAgrees v (cubeCorner v) := by
  intro i; cases h : v i <;> simp [cubeCorner,h]

theorem agrees_point (v : Word m) (i : Fin m) (h : t ∈ Set.Ioo (0:ℝ) 1) :
    trialAgrees v (cutPoint v i t) := by
  intro k
  by_cases hk : k = i
  · subst k
    have hh := (cut_on_edge v i h).1
    exact ⟨fun he => (hh.1.ne he.symm).elim,fun he => (hh.2.ne he).elim⟩
  rw [cut_fixed _ _ hk]
  exact agrees_corner v k

theorem cut_service (hm : 1 ≤ m) (hr : cutRadii S r) (hx : x ∈ cutBody S r)
    (ha : ∀ i, 0 < a i) (hg : trialAgrees v x)
    (hrows : ∀ w ∈ S, w ≠ v → cutValue r w x = 1 →
      ∃ i, w = flipAt v i ∧ cutRow r v a i) :
    Illuminates (cutBody S r) (inwardAt v a) x := by
  let d := inwardAt v a
  have hd : pointsIn v d := ⟨a,ha,rfl⟩
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hco (i : Fin m) : ∀ᶠ t : ℝ in 𝓝[>] 0, (x + t • d) i ∈ Set.Ioo (0:ℝ) 1 := by
    have hc : Continuous (fun t : ℝ => x i + t * d i) := by fun_prop
    obtain ⟨h0,h1⟩ := hx.1 i
    change ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < x i + t * d i ∧ x i + t * d i < 1
    apply Eventually.and
    · rcases h0.eq_or_lt with h|h
      · have hdi : 0 < d i := by simp [d,inwardAt,trialSign,(hg i).1 h.symm,ha i]
        exact ht.mono fun t ht => by nlinarith
      exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using h :
        0 < x i + (0:ℝ) * d i))).filter_mono nhdsWithin_le_nhds
    rcases h1.eq_or_lt with h|h
    · have hdi : d i < 0 := by simp [d,inwardAt,trialSign,(hg i).2 h,ha i]
      exact ht.mono fun t ht => by nlinarith
    exact (hc.continuousAt.eventually (gt_mem_nhds (by simpa using h :
      x i + (0:ℝ) * d i < 1))).filter_mono nhdsWithin_le_nhds
  have hall := Filter.eventually_all.mpr hco
  have hcut (w : Word m) : ∀ᶠ t : ℝ in 𝓝[>] 0, w ∈ S → 1 < cutValue r w (x + t • d) := by
    by_cases hw : w ∈ S
    case neg => exact Eventually.of_forall fun _ h => (hw h).elim
    rcases (hx.2 w hw).eq_or_lt with he | hlt
    · have hf : form (cutNormal r w) d < 0 := by
        by_cases h : w = v
        · subst w
          exact preferred_inward (cut_normal_ne hr hw ⟨0,hm⟩) (cut_normal_prefers hr hw) hd
        obtain ⟨i,rfl,hi⟩ := hrows w hw h he.symm
        exact (cut_cross _ _ _ _).mpr hi
      filter_upwards [hall,ht] with t hc ht
      intro _
      have hc' : x + t • d ∈ unitCube m := fun i => Set.Ioo_subset_Icc_self (hc i)
      rw [cut_plane _ _ hx.1] at he
      rw [cut_plane _ _ hc',map_add,map_smul,smul_eq_mul]
      linarith [mul_neg_of_pos_of_neg ht hf]
    have hc : Continuous (fun t : ℝ => cutValue r w (x + t • d)) :=
      (cut_continuous _ _).comp (by fun_prop)
    exact ((hc.continuousAt.eventually (lt_mem_nhds (show 1 < cutValue r w (x + (0:ℝ) • d)
      by simpa using hlt))).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
  obtain ⟨t,ht,hc,hw⟩ := (ht.and (hall.and (Filter.eventually_all.mpr hcut))).exists
  exact ⟨points_ne hm hd,t,ht,cut_inside hc hw⟩

end NearCube
