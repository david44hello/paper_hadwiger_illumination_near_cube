-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Translation

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem fixed_control (hK : K ⊆ Q n) (hr : 2/3 ≤ r) (hr' : r < 1)
    (hp : fixedPointAt K w r p) (hy : y ∈ K)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ l, depth w y l - depth w p l ≤ B*(r+depth w p l)) :
    ∀ l, depth w p l - depth w y l ≤ B*(r-depth w p l) := by
  intro k
  by_contra! hk
  have hgap (l : Fin n) : 0 < r - depth w p l :=
    sub_pos.mpr (hp.2.1 l)
  let f : Fin n → ℝ := fun l =>
    (depth w p l - depth w y l) / (r - depth w p l)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ f
    ⟨k, Finset.mem_univ k⟩
  let M := f j
  have hBM : B < M := by
    have hk' : B < f k := (lt_div_iff₀ (hgap k)).mpr hk
    exact lt_of_lt_of_le hk' (hj k (Finset.mem_univ k))
  have hM : 0 < M := lt_of_le_of_lt hB hBM
  have hup (l : Fin n) :
      depth w p l - depth w y l ≤ M * (r - depth w p l) := by
    apply (div_le_iff₀ (hgap l)).mp
    exact hj l (Finset.mem_univ l)
  have heq : depth w p j - depth w y j = M * (r - depth w p j) := by
    exact (div_mul_cancel₀ _ (hgap j).ne').symm
  have hdown (l : Fin n) :
      depth w y l - depth w p l < M * (r + depth w p l) := by
    have hpos : 0 < r + depth w p l := by
      linarith only [hr, (depth_in_cube hK hp.1 w l).1]
    exact lt_of_le_of_lt (hbound l) (mul_lt_mul_of_pos_right hBM hpos)
  let t := M / (1 + M)
  have hden : 0 < 1 + M := by linarith only [hM]
  have ht : 0 < t := div_pos hM hden
  have ht1 : t < 1 := by
    apply (div_lt_iff₀ hden).mpr
    linarith
  have htM : (1 - t) * M = t := by
    have hmul : t * (1 + M) = M := div_mul_cancel₀ _ hden.ne'
    linarith only [hmul]
  have hDj : depth w p j - (1 - t) * depth w y j = r * t := by
    have hscaled :
        (1 - t) * (depth w p j - depth w y j) =
          t * (r - depth w p j) := by
      rw [heq, ← mul_assoc, htM]
    linarith only [hscaled]
  refine hp.2.2 j y hy t ht ht1.le ?_ ?_ ?_
  · have hbase : 2 * (1 - r) ≤ r := by linarith only [hr]
    exact le_trans (mul_le_mul_of_nonneg_right hbase ht.le) hDj.ge
  · exact hDj.le
  · intro l hlj
    have hlow := mul_lt_mul_of_pos_left (hdown l) (sub_pos.mpr ht1)
    have hhigh := mul_le_mul_of_nonneg_left (hup l) (sub_nonneg.mpr ht1.le)
    rw [← mul_assoc, htM] at hlow hhigh
    simp only [if_neg hlj, zero_sub, zero_add]
    constructor
    · linarith only [hlow]
    · linarith only [hhigh]

end NearCube
