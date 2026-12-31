-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Frames

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private lemma endpoint_gaps (X Y s t : ℝ) {e L u m M : ℝ}
    (he : 0 < e) (he' : e ≤ 1/3)
    (hwidth : M - m ≤ L + 2*u)
    (hx : X + u*s ≤ M) (hy : m ≤ Y + u*t)
    (hM : M ≤ Y + L + u) (hm : X - L - u ≤ m)
    (hgood :
      X - Y + u*(2-(1-s)-(1+t)) > (1-e/2)*(L+2*u) ∨
       (0 < X - Y - (1-e/2)*L + u*(e-(1-s)-(e/2)*(1+t)) ∧
        0 < X - Y - (1-e/2)*L + u*(e-(1+t)-(e/2)*(1-s)))) :
    M - (X + u*s) < e/2 * (M-m) ∧
    (Y + u*t) - m < e/2 * (M-m) := by
  have hC : 0 ≤ 1 - e/2 := by linarith only [he']
  have hd : 0 ≤ e/2 := by linarith only [he]
  rcases hgood with hsep | ⟨hpos, hneg⟩
  · have hscale := mul_le_mul_of_nonneg_left hwidth hC
    constructor
    · linear_combination hsep + hscale + hy
    · linear_combination hsep + hscale + hx
  · constructor
    · have h₁ := mul_le_mul_of_nonneg_left hM hC
      have h₂ := mul_le_mul_of_nonneg_left hy hd
      linear_combination hpos + h₁ + h₂
    · have h₁ := mul_le_mul_of_nonneg_left hm hC
      have h₂ := mul_le_mul_of_nonneg_left hx hd
      linear_combination hneg + h₁ + h₂

theorem normalize_row {n : ℕ} (i : Fin n) {K : Set (Euc n)} (hK : IsConvexBody K)
    (hout : K ⊆ Q n) (p : Word n → Euc n) (hp : ∀ w, p w ∈ K)
    {e L u : ℝ} (he : 0 < e) (he' : e ≤ 1/3) (hu : 0 ≤ u)
    (f : Euc n →ₗ[ℝ] ℝ) (hw : ∀ x ∈ K, ∀ y ∈ K, f x - f y ≤ L)
    (good : ∀ w : Word n, w i = true → ∀ v : Word n, v i = false →
      (∀ j, j ≠ i → w j = v j) →
      let Y := f (p w) - f (p v)
      let a := 1 - p w i
      let b := 1 + p v i
      Y + u*(2-a-b) > (1-e/2)*(L+2*u) ∨
       (0 < Y - (1-e/2)*L + u*(e-a-(e/2)*b) ∧
        0 < Y - (1-e/2)*L + u*(e-b-(e/2)*a))) :
    ∃ (g : Euc n →ₗ[ℝ] ℝ) (b : ℝ),
      (∀ x ∈ K, |g x + b| ≤ 1) ∧ ∀ w, 1-e < signedVertex w i * (g (p w) + b) := by
  let coord : Euc n →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro c x
        rfl }
  let g₀ : Euc n →ₗ[ℝ] ℝ := f + u • coord
  have hg₀ (x : Euc n) : g₀ x = f x + u * x i := rfl
  have hcoord (x : Euc n) (hx : x ∈ K) :
      -u ≤ u * x i ∧ u * x i ≤ u := by
    have hxi : |x i - (0 : Euc n) i| ≤ 1 := hout hx i
    change |x i - (0 : ℝ)| ≤ 1 at hxi
    rw [sub_zero, abs_le] at hxi
    constructor
    · simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left hxi.1 hu
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hxi.2 hu
  have hc : Continuous (fun x => g₀ x) :=
    g₀.continuous_of_finiteDimensional
  obtain ⟨lo, hlo, hmin⟩ :=
    hK.isCompact.exists_isMinOn hK.nonempty hc.continuousOn
  obtain ⟨hi, hhi, hmax⟩ :=
    hK.isCompact.exists_isMaxOn hK.nonempty hc.continuousOn
  let m := g₀ lo
  let M := g₀ hi
  have hlower (x : Euc n) (hx : x ∈ K) : m ≤ g₀ x :=
    hmin hx
  have hupper (x : Euc n) (hx : x ∈ K) : g₀ x ≤ M :=
    hmax hx
  have hwidth : M - m ≤ L + 2*u := by
    change g₀ hi - g₀ lo ≤ L + 2*u
    rw [hg₀ hi, hg₀ lo]
    linarith only [hw hi hhi lo hlo, (hcoord hi hhi).2, (hcoord lo hlo).1]
  have hedge (w : Word n) (hwi : w i = true)
      (v : Word n) (hvi : v i = false)
      (hag : ∀ j, j ≠ i → w j = v j) :
      M - g₀ (p w) < e/2 * (M-m) ∧
      g₀ (p v) - m < e/2 * (M-m) := by
    have hx : f (p w) + u * p w i ≤ M := by
      rw [← hg₀ (p w)]
      exact hupper (p w) (hp w)
    have hy : m ≤ f (p v) + u * p v i := by
      rw [← hg₀ (p v)]
      exact hlower (p v) (hp v)
    have hM : M ≤ f (p v) + L + u := by
      change g₀ hi ≤ f (p v) + L + u
      rw [hg₀ hi]
      linarith only [hw hi hhi (p v) (hp v), (hcoord hi hhi).2]
    have hm : f (p w) - L - u ≤ m := by
      change f (p w) - L - u ≤ g₀ lo
      rw [hg₀ lo]
      linarith only [hw (p w) (hp w) lo hlo, (hcoord lo hlo).1]
    rw [hg₀ (p w), hg₀ (p v)]
    exact endpoint_gaps (f (p w)) (f (p v)) (p w i) (p v i)
      he he' hwidth hx hy hM hm (good w hwi v hvi hag)
  have hpos (w : Word n) (hwi : w i = true) :
      M - g₀ (p w) < e/2 * (M-m) := by
    exact (hedge w hwi (Function.update w i false) (by simp)
      (by
        intro j hj
        rw [Function.update_of_ne hj])).1
  have hneg (v : Word n) (hvi : v i = false) :
      g₀ (p v) - m < e/2 * (M-m) := by
    exact (hedge (Function.update v i true) (by simp) v hvi
      (by
        intro j hj
        rw [Function.update_of_ne hj])).2
  have hW : 0 < M - m := by
    let w : Word n := fun _ => true
    have hgap := hpos w rfl
    have hmul : 0 < e/2 * (M-m) :=
      lt_of_le_of_lt (sub_nonneg.mpr (hupper (p w) (hp w))) hgap
    by_contra hn
    have hd : 0 ≤ e/2 := by linarith only [he]
    exact (not_lt_of_ge
      (mul_nonpos_of_nonneg_of_nonpos hd (le_of_not_gt hn))) hmul
  have hnorm (x : Euc n) :
      ((2 / (M-m)) • g₀) x + -(M+m)/(M-m) =
        (2 * g₀ x - (M+m))/(M-m) := by
    change (2 / (M-m)) * g₀ x + -(M+m)/(M-m) = _
    ring
  refine ⟨(2 / (M-m)) • g₀, -(M+m)/(M-m), ?_, ?_⟩
  · intro x hx
    rw [hnorm x, abs_le, le_div_iff₀ hW, div_le_iff₀ hW]
    constructor <;> linarith only [hlower x hx, hupper x hx]
  · intro w
    rw [hnorm (p w), ← mul_div_assoc, lt_div_iff₀ hW]
    cases hwi : w i with
    | false =>
      have hs : signedVertex w i = -1 := by
        change (if w i then (1 : ℝ) else -1) = -1
        simp [hwi]
      rw [hs]
      have hgap := hneg w hwi
      linear_combination 2 * hgap
    | true =>
      have hs : signedVertex w i = 1 := by
        change (if w i then (1 : ℝ) else -1) = 1
        simp [hwi]
      rw [hs]
      have hgap := hpos w hwi
      linear_combination 2 * hgap

end NearCube
