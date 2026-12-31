-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EqualData
public import NearCube.Service
public import NearCube.FaceBound

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {H : Finset (Fin m)} {y : Euc m} {b v : Word m}
  {u : Coords m} {a : Word m → Coords m}

private lemma extract_parity_sign (v : Word m) :
    paritySign v = 1 ∨ paritySign v = -1 := by
  have hprod (s : Finset (Fin m)) :
      (∏ j ∈ s, diagonal v j) = 1 ∨ (∏ j ∈ s, diagonal v j) = -1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      rcases diagonal_entry v i with h | h <;>
        rcases ih with h' | h' <;> simp [h, h']
  exact hprod Finset.univ

private lemma extract_bias_ne_zero (p : Fin m) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (v : Word m) :
    bias p ε v ≠ 0 := by
  have hp : 0 < 1 + ε * paritySign v := by
    rcases extract_parity_sign v with h | h <;> rw [h] <;> linarith
  have hd : diagonal v p ≠ 0 := by
    rcases diagonal_entry v p with h | h <;> rw [h] <;> norm_num
  intro he
  have he' := congrArg (fun x : Euc m => x p) he
  change (1 + if p = p then ε * paritySign v else 0) * diagonal v p = 0 at he'
  rw [if_pos rfl] at he'
  exact (mul_ne_zero hp.ne' hd) he'

private lemma extract_form_smul (c : ℝ) (u : Coords m) (x : Euc m) :
    form (c • u) x = c * form u x := by
  rw [form_apply, form_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  change c * u i * x i = c * (u i * x i)
  exact mul_assoc _ _ _

private lemma extract_unit_form {F : Set (Euc m)} (hF : IsConvexBody F)
    {z d : Euc m} (hz : z ∈ frontier F) (hd : d ≠ 0)
    (hf : ¬ Illuminates F d z) :
    ∃ u : Coords m, ‖u‖ = 1 ∧
      (∀ q ∈ F, form u q ≤ form u z) ∧ 0 ≤ form u d := by
  obtain ⟨u, hu, hs, hw⟩ := fail_form hF hz hd hf
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hc : 0 < ‖u‖⁻¹ := inv_pos.mpr hn
  refine ⟨‖u‖⁻¹ • u, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, inv_mul_cancel₀ hn.ne']
  · intro q hq
    rw [extract_form_smul, extract_form_smul]
    exact mul_le_mul_of_nonneg_left (hs q hq) hc.le
  · rw [extract_form_smul]
    exact mul_nonneg hc.le hw

private lemma extract_support_le {x y z : Euc m} {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hz : z = t • x + (1-t) • y) (u : Coords m)
    (hx : form u x ≤ form u z) :
    form u z ≤ form u y := by
  have he : form u z = t * form u x + (1-t) * form u y := by
    rw [hz, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
  have htx := mul_le_mul_of_nonneg_left hx ht
  have hp : 0 < 1 - t := by linarith
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [he, htx]

theorem joint_extract (hk : 1 ≤ k) (hm : m = 3*k) (p : Fin m)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (hf : ¬ universal (faceFamily m k) (Finset.univ.image (bias p ε))) :
    ∃ (H : Finset (Fin m)) (b : Word m) (y : Euc m) (a : Word m → Coords m),
      H.card = k ∧ y ∈ unitCube m ∧ atEnds H b y ∧ joint k y a ∧
      ∀ v, ‖a v‖ = 1 ∧ 0 ≤ form (a v) (bias p ε v) := by
  have hne : ∀ v : Word m, bias p ε v ≠ 0 :=
    extract_bias_ne_zero p hε hε'
  have hfail : ∃ F ∈ faceFamily m k, ∃ z ∈ frontier F,
      ∀ v : Word m, ¬ Illuminates F (bias p ε v) z := by
    by_contra h
    apply hf
    constructor
    · intro hzero
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hzero
      exact hne v hv
    · intro F hF z hz
      by_contra hnone
      apply h
      refine ⟨F, hF, z, hz, ?_⟩
      intro v hv
      exact hnone ⟨bias p ε v,
        Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, hv⟩
  obtain ⟨F, hF, z, hz, hmiss⟩ := hfail
  have hbody : IsConvexBody F := face_body hk (by omega) hF
  have hsub : F ⊆ unitCube m := hF.2.2.1
  have hfaces : meetsFaces k F := hF.2.2.2
  have hzF : z ∈ F := hbody.frontier_subset hz
  obtain ⟨H, t, x, y, hH, ht, ht', hx, hy, heq, hend⟩ :=
    face_decomp (k := k) (by omega) hsub (fill_projection hF) hzF
  have hforms : ∀ v : Word m, ∃ u : Coords m, ‖u‖ = 1 ∧
      (∀ q ∈ F, form u q ≤ form u z) ∧ 0 ≤ form u (bias p ε v) := by
    intro v
    exact extract_unit_form hbody hz (hne v) (hmiss v)
  choose a ha using hforms
  have hzy : ∀ v, form (a v) z ≤ form (a v) y := by
    intro v
    exact extract_support_le ht ht' heq (a v) ((ha v).2.1 x hx)
  let b : Word m := fun i => decide (y i = 1)
  have hb : atEnds H b y := by
    intro i hi
    change y i = if decide (y i = 1) then (1 : ℝ) else 0
    rcases hend i hi with h | h <;> simp [h]
  have hj : joint k y a := by
    intro J hJ w
    obtain ⟨q, hq, hfix⟩ := hfaces J hJ w
    refine ⟨q, hsub hq, hfix, ?_⟩
    intro v
    exact ((ha v).2.1 q hq).trans (hzy v)
  refine ⟨H, b, y, a, hH, hy, hb, hj, ?_⟩
  intro v
  exact ⟨(ha v).1, (ha v).2.2⟩

end NearCube
