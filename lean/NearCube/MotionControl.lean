-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Translation

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem motion_control (hK : K ⊆ Q n) (hr : 2/3 ≤ r) (hr' : r < 1)
    (hp : fixedPointAt K w r p) {A : ℝ} (hx : limited K w r i A x)
    (control : ∀ M : ℝ, 0 ≤ M →
      (∀ l, depth w x l - depth w p l ≤ M*(r+depth w p l)) →
      ∀ l, depth w p l - depth w x l ≤ M*(r-depth w p l))
    {B : ℝ} (hB : 0 ≤ B)
    (hi : depth w x i - depth w p i ≤ B*(r+depth w p i))
    (hi' : depth w x i - depth w p i ≤ B*(r-depth w p i+A))
    (hi'' : depth w p i - depth w x i ≤ B*(r+depth w p i-A))
    (hden : 0 < r + depth w p i - A) (hA : 0 ≤ A) :
    (depth w p i - depth w x i ≤ B*(r-depth w p i)) ∧
    ∀ l, l ≠ i → |depth w x l - depth w p l| ≤ B*(r-depth w p l) := by
  have hr0 : 0 < r := by linarith only [hr]
  have hp0 (l : Fin n) : 0 ≤ depth w p l :=
    (depth_in_cube hK hp.1 w l).1
  have hscale (l : Fin n) : 0 < r - depth w p l :=
    sub_pos.mpr (hp.2.1 l)
  have hrev (M : ℝ) (hBM : B ≤ M)
      (hM : ∀ l, l ≠ i → depth w x l - depth w p l ≤ M*(r-depth w p l)) :
      ∀ l, depth w p l - depth w x l ≤ M*(r-depth w p l) := by
    refine control M (hB.trans hBM) ?_
    intro l
    by_cases hli : l = i
    · subst l
      exact hi.trans
        (mul_le_mul_of_nonneg_right hBM (add_nonneg hr0.le (hp0 i)))
    · have hle : r - depth w p l ≤ r + depth w p l := by
        linarith only [hp0 l]
      exact (hM l hli).trans
        (mul_le_mul_of_nonneg_left hle (hB.trans hBM))
  have hforward : ∀ l, l ≠ i →
      depth w x l - depth w p l ≤ B*(r-depth w p l) := by
    intro k hki
    by_contra hnot
    have hk : B*(r-depth w p k) < depth w x k - depth w p k :=
      lt_of_not_ge hnot
    let f : Fin n → ℝ := fun l =>
      (depth w x l - depth w p l) / (r - depth w p l)
    let s : Finset (Fin n) := Finset.univ.erase i
    have hmem (l : Fin n) : l ∈ s ↔ l ≠ i := by
      simp [s]
    have hs : s.Nonempty := ⟨k, (hmem k).mpr hki⟩
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s f hs
    have hji : j ≠ i := (hmem j).mp hj
    let F : ℝ := f j
    have hBk : B < f k := by
      change B < (depth w x k - depth w p k) / (r - depth w p k)
      exact (lt_div_iff₀ (hscale k)).mpr hk
    have hBF : B < F :=
      lt_of_lt_of_le hBk (hmax k ((hmem k).mpr hki))
    have hF0 : 0 < F := lt_of_le_of_lt hB hBF
    have hF1 : F < 1 := by
      change (depth w x j - depth w p j) / (r - depth w p j) < 1
      rw [div_lt_iff₀ (hscale j), one_mul]
      linarith only [hx.2.1 j hji]
    have hmax' (l : Fin n) (hli : l ≠ i) :
        depth w x l - depth w p l ≤ F*(r-depth w p l) := by
      apply (div_le_iff₀ (hscale l)).mp
      exact hmax l ((hmem l).mpr hli)
    have hback := hrev F hBF.le hmax'
    have hjEq : F * (r - depth w p j) = depth w x j - depth w p j := by
      change (depth w x j - depth w p j) / (r - depth w p j) *
        (r - depth w p j) = depth w x j - depth w p j
      exact div_mul_cancel₀ _ (hscale j).ne'
    have hD : depth w x j - (1-F)*depth w p j = r*F := by
      linarith only [hjEq]
    refine hx.2.2 j hji p hp.1 F hF0 hF1.le ?_ hD.le ?_
    · have htest : 2*(1-r) ≤ r := by linarith only [hr]
      exact (mul_le_mul_of_nonneg_right htest hF0.le).trans hD.ge
    · intro l _
      change ((if l = i then A else 0) - r)*F <
          depth w x l - (1-F)*depth w p l ∧
        depth w x l - (1-F)*depth w p l ≤
          ((if l = i then A else 0) + r)*F
      by_cases hli : l = i
      · subst l
        rw [if_pos rfl]
        constructor
        · have hlt := lt_of_le_of_lt hi'' (mul_lt_mul_of_pos_right hBF hden)
          linarith only [hlt]
        · have hle := hi'.trans
            (mul_le_mul_of_nonneg_right hBF.le (add_nonneg (hscale i).le hA))
          linarith only [hle]
      · rw [if_neg hli]
        constructor
        · rcases eq_or_lt_of_le (hp0 l) with hzero | hpos
          · rw [← hzero, mul_zero]
            linarith only [(depth_in_cube hK hx.1 w l).1, mul_pos hr0 hF0]
          · linarith only [hback l, mul_pos hF0 hpos]
        · linarith only [hmax' l hli]
  have hback := hrev B le_rfl hforward
  refine ⟨hback i, ?_⟩
  intro l hli
  exact abs_le.mpr ⟨by linarith only [hback l], hforward l hli⟩

end NearCube
