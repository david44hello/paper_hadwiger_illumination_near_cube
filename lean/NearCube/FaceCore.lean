-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private def coreCoord {m : ℕ} (i : Fin m) : Euc m →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma core_coefficients {m : ℕ} (f : Euc m →ₗ[ℝ] ℝ) :
    ∃ a : Fin m → ℝ, ∀ x : Euc m, f x = ∑ i, a i * x i := by
  let e : Fin m → Euc m := fun i => EuclideanSpace.single i (1 : ℝ)
  refine ⟨fun i => f (e i), ?_⟩
  intro x
  have hx : (∑ i, x i • e i) = x := by
    ext j
    change coreCoord j (∑ i, x i • e i) = x j
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    change (∑ i : Fin m, x i * (Pi.single i (1 : ℝ) : Fin m → ℝ) j) = x j
    simp [Pi.single_apply, mul_ite]
  calc
    f x = f (∑ i, x i • e i) := congrArg f hx.symm
    _ = ∑ i, f (e i) * x i := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm]

private lemma core_small_weights {m : ℕ} (a : Fin m → ℝ) (k : ℕ) (hkm : k ≤ m) :
    ∃ H : Finset (Fin m), H.card = k ∧
      ∃ t : ℝ, 0 ≤ t ∧ (∀ i ∈ H, |a i| ≤ t) ∧ ∀ i ∉ H, t ≤ |a i| := by
  induction k with
  | zero =>
    refine ⟨∅, by simp, 0, le_rfl, ?_, ?_⟩
    · simp
    · exact fun i _ => abs_nonneg (a i)
  | succ k ih =>
    obtain ⟨H, hH, t, ht, hin, hout⟩ := ih (by omega)
    have hne : (Finset.univ \ H).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ H),
        Finset.card_univ, Fintype.card_fin, hH]
      omega
    obtain ⟨j, hj, hmin⟩ :=
      Finset.exists_min_image (Finset.univ \ H) (fun i => |a i|) hne
    have hj' : j ∉ H := (Finset.mem_sdiff.mp hj).2
    refine ⟨insert j H, ?_, |a j|, abs_nonneg _, ?_, ?_⟩
    · simp [hj', hH]
    · intro i hi
      rcases Finset.mem_insert.mp hi with hij | hi'
      · subst i
        exact le_rfl
      · exact (hin i hi').trans (hout j hj')
    · intro i hi
      apply hmin i
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ i, fun hi' => hi (Finset.mem_insert.mpr (.inr hi'))⟩

private lemma core_free_coord {a t x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (ha : |a| ≤ t) :
    t * endpointDist x - t ≤ a * y - a * x := by
  have hrx : endpointDist x ≤ x := min_le_left _ _
  have hrx' : endpointDist x ≤ 1 - x := min_le_right _ _
  have hslack := mul_nonneg (sub_nonneg.mpr ha)
    (sub_nonneg.mpr (hrx.trans hx.2))
  rcases le_total 0 a with hp | hn
  · rw [abs_of_nonneg hp] at hslack
    linarith only [hslack, mul_nonneg hp hy.1,
      mul_le_mul_of_nonneg_left hrx' hp]
  · rw [abs_of_nonpos hn] at hslack
    have hn' : 0 ≤ -a := neg_nonneg.mpr hn
    linarith only [hslack, mul_le_mul_of_nonneg_left hy.2 hn',
      mul_le_mul_of_nonneg_left hrx hn']

private lemma core_fixed_coord {a t x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (ha : t ≤ |a|)
    (hy : y = if 0 ≤ a then (1 : ℝ) else 0) :
    t * endpointDist x ≤ a * y - a * x := by
  have hr : 0 ≤ endpointDist x := le_min hx.1 (sub_nonneg.mpr hx.2)
  refine (mul_le_mul_of_nonneg_right ha hr).trans ?_
  rw [hy]
  by_cases hp : 0 ≤ a
  · rw [if_pos hp, abs_of_nonneg hp]
    have hr' : endpointDist x ≤ 1 - x := min_le_right _ _
    linarith only [mul_le_mul_of_nonneg_left hr' hp]
  · have hn : a ≤ 0 := (lt_of_not_ge hp).le
    rw [if_neg hp, abs_of_nonpos hn]
    have hr' : endpointDist x ≤ x := min_le_left _ _
    linarith only [mul_le_mul_of_nonneg_left hr' (neg_nonneg.mpr hn)]

private lemma core_contact {m k : ℕ} (hkm : k ≤ m) {F : Set (Euc m)}
    (hsub : F ⊆ unitCube m) (hfaces : meetsFaces k F)
    {c : Euc m} (hc : c ∈ unitCube m)
    (hs : (k : ℝ) ≤ ∑ i, endpointDist (c i)) (a : Fin m → ℝ) :
    ∃ y ∈ F, (∑ i, a i * c i) ≤ ∑ i, a i * y i := by
  obtain ⟨H, hH, t, ht, hin, hout⟩ := core_small_weights a k hkm
  let w : Word m := fun i => decide (0 ≤ a i)
  obtain ⟨y, hy, hfix⟩ := hfaces H hH w
  refine ⟨y, hy, ?_⟩
  have hsum :
      (∑ i, (t * endpointDist (c i) - (if i ∈ H then t else 0))) ≤
        ∑ i, (a i * y i - a i * c i) := by
    refine Finset.sum_le_sum ?_
    intro i _
    by_cases hi : i ∈ H
    · rw [if_pos hi]
      exact core_free_coord (hc i) (hsub hy i) (hin i hi)
    · rw [if_neg hi, sub_zero]
      apply core_fixed_coord (hc i) (hout i hi)
      rw [hfix i hi]
      change (if w i then (1 : ℝ) else 0) = _
      simp [w]
  have hcount : (∑ i : Fin m, if i ∈ H then t else 0) = (k : ℝ) * t := by
    have hfilter : (Finset.univ.filter fun i => i ∈ H) = H := by
      ext i
      simp
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, hH, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcount,
    Finset.sum_sub_distrib] at hsum
  have hzero : 0 ≤ t * (∑ i, endpointDist (c i)) - (k : ℝ) * t := by
    apply sub_nonneg.mpr
    rw [mul_comm (k : ℝ) t]
    exact mul_le_mul_of_nonneg_left hs ht
  exact sub_nonneg.mp (hzero.trans hsum)

private lemma core_mem {m k : ℕ} (hkm : k ≤ m) {F : Set (Euc m)}
    (hF : F ∈ faceFamily m k) {c : Euc m} (hc : c ∈ unitCube m)
    (hs : (k : ℝ) ≤ ∑ i, endpointDist (c i)) :
    c ∈ F := by
  rcases hF with ⟨hcompact, hconv, hsub, hfaces⟩
  by_contra h
  obtain ⟨f, b, hb, hbc⟩ :=
    geometric_hahn_banach_closed_point hconv hcompact.isClosed h
  obtain ⟨a, ha⟩ := core_coefficients f.toLinearMap
  obtain ⟨y, hy, hle⟩ := core_contact hkm hsub hfaces hc hs a
  have hfc : f c ≤ f y := by
    change f.toLinearMap c ≤ f.toLinearMap y
    rw [ha c, ha y]
    exact hle
  exact (not_lt_of_ge hfc) ((hb y hy).trans hbc)

theorem core_inside {m k : ℕ} (hk : 1 ≤ k) (hm : 2*k < m) {F : Set (Euc m)}
    (hF : F ∈ faceFamily m k) {c : Euc m}
    (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1)
    (hs : (k : ℝ) < ∑ i, endpointDist (c i)) :
    c ∈ interior F := by
  have hkm : k ≤ m := by omega
  have hcoord (i : Fin m) : Continuous (fun x : Euc m => x i) :=
    (coreCoord i).continuous_of_finiteDimensional
  have hsum : Continuous (fun x : Euc m => ∑ i, endpointDist (x i)) := by
    apply continuous_finsetSum
    intro i _
    unfold endpointDist
    exact (hcoord i).min (continuous_const.sub (hcoord i))
  let U : Set (Euc m) :=
    ⋂ i : Fin m, (fun x : Euc m => x i) ⁻¹' Set.Ioo (0 : ℝ) 1
  let V : Set (Euc m) :=
    {x | (k : ℝ) < ∑ i, endpointDist (x i)}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_Ioo.preimage (hcoord i)
  have hV : IsOpen V := isOpen_lt continuous_const hsum
  have hcU : c ∈ U := Set.mem_iInter.mpr fun i => hc i
  have hcV : c ∈ V := hs
  have hsub : U ∩ V ⊆ F := by
    rintro x ⟨hxU, hxV⟩
    have hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := Set.mem_iInter.mp hxU
    have hxQ : x ∈ unitCube m := fun i => ⟨(hx i).1.le, (hx i).2.le⟩
    have hxs : (k : ℝ) < ∑ i, endpointDist (x i) := hxV
    exact core_mem hkm hF hxQ hxs.le
  exact interior_maximal hsub (hU.inter hV) ⟨hcU, hcV⟩

end NearCube
