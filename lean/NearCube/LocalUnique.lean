-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

private lemma local_scaled_bound {u v M : ℝ} (hM : 0 < M) (hu : u < r)
    (h : (u - v) / (r - u) ≤ M) :
    M⁻¹ * (u - v) ≤ r - u := by
  have h₁ := (div_le_iff₀ (sub_pos.mpr hu)).mp h
  have h₂ := mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr hM).le
  rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul] at h₂
  exact h₂

private lemma local_guard_contradiction (ho : K ⊆ Q n)
    (hx : fixedLocal K w x r) (hy : fixedLocal K w y r)
    {M : ℝ} (hM : 0 < M)
    (hxy : ∀ l, (depth w x l - depth w y l) / (r - depth w x l) ≤ M)
    (hyx : ∀ l, (depth w y l - depth w x l) / (r - depth w y l) ≤ M)
    (hj : (depth w x j - depth w y j) / (r - depth w x j) = M) :
    False := by
  have hstep : depth w x j + M⁻¹ * (depth w x j - depth w y j) = r := by
    have he := (div_eq_iff (sub_pos.mpr (hx.2.1 j)).ne').mp hj
    rw [he, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
    linarith
  refine hx.2.2 j y hy.1 M⁻¹ (inv_pos.mpr hM).le ?_ ?_ ?_
  · simpa only [sub_zero] using hstep.ge
  · exact hstep.le
  · intro l hlj
    simp only [if_neg hlj, zero_sub, zero_add]
    have hx0 := (depth_in_cube ho hx.1 w l).1
    have hupper := local_scaled_bound hM (hx.2.1 l) (hxy l)
    have hlower := local_scaled_bound hM (hy.2.1 l) (hyx l)
    constructor
    · rcases lt_or_ge (depth w x l) (depth w y l) with hlt | hge
      · linarith only [hx0, hlt, hlower]
      · have hn := mul_nonneg (inv_pos.mpr hM).le (sub_nonneg.mpr hge)
        linarith only [hx0, hx.2.1 l, hn]
    · linarith only [hupper]

theorem local_unique (ho : K ⊆ Q n) (hp : fixedLocal K w p r)
    (hx : fixedLocal K w x r) : p = x := by
  suffices hd : ∀ l, depth w p l = depth w x l by
    ext l
    have hv : signedVertex w l ≠ 0 := by
      change (if w l then (1 : ℝ) else -1) ≠ 0
      split <;> norm_num
    have hl := hd l
    change 1 - signedVertex w l * p l = 1 - signedVertex w l * x l at hl
    change p l = x l
    apply mul_left_cancel₀ hv
    linarith only [hl]
  intro k
  by_contra hne
  let f : Fin n → ℝ := fun l =>
    (depth w p l - depth w x l) / (r - depth w p l)
  let g : Fin n → ℝ := fun l =>
    (depth w x l - depth w p l) / (r - depth w x l)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n)) (fun l => max (f l) (g l))
    ⟨k, Finset.mem_univ k⟩
  let M := max (f j) (g j)
  have hf (l : Fin n) : f l ≤ M :=
    (le_max_left (f l) (g l)).trans (hj l (Finset.mem_univ l))
  have hg (l : Fin n) : g l ≤ M :=
    (le_max_right (f l) (g l)).trans (hj l (Finset.mem_univ l))
  have hM : 0 < M := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < g k :=
        div_pos (sub_pos.mpr hlt) (sub_pos.mpr (hx.2.1 k))
      exact hpos.trans_le (hg k)
    · have hpos : 0 < f k :=
        div_pos (sub_pos.mpr hgt) (sub_pos.mpr (hp.2.1 k))
      exact hpos.trans_le (hf k)
  rcases le_total (f j) (g j) with hle | hle
  · have he : g j = M := (max_eq_right hle).symm
    exact local_guard_contradiction (j := j) ho hx hp hM hg hf he
  · have he : f j = M := (max_eq_left hle).symm
    exact local_guard_contradiction (j := j) ho hp hx hM hf hg he

end NearCube
