-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateObstruction
public import NearCube.RateMinimum

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {d : Euc m} {w v : Word m} {a : ℝ}

theorem direction_sign (hm : 0 < m) (ha : 0 < a)
    (h : Illuminates (truncated m a) d (signedVertex w)) (i : Fin m) :
    w i = decide (d i < 0) := by
  obtain ⟨_,s,hs,hx⟩ := h
  have h1 := abs_lt.mp ((trunc_strict hm ha hx).1 i)
  change -1 < (if w i then (1:ℝ) else -1) + s*d i ∧
    (if w i then (1:ℝ) else -1) + s*d i < 1 at h1
  cases he : w i
  · simp [he] at h1
    have hh : 0 < d i := pos_of_mul_pos_right (show 0 < s*d i by linarith) hs.le
    simp [hh.not_gt]
  simp [he] at h1
  have hh : d i < 0 := neg_of_mul_neg_right (show s*d i < 0 by linarith) hs.le
  simp [hh]

/-- Remark 14.2. Even a list as large as the number of cube vertices
is too short for the quarter truncation. -/
theorem quarter_obstruction (hm : 5 ≤ m) :
    2^m < universalCount m (1/4) := by
  have hm' : 0 < m := by omega
  obtain ⟨D,he,hD⟩ := universal_minimum hm' (by norm_num : (0:ℝ) < 1/4)
  have hu := (trunc_lists_iff hm' (by norm_num) hD.1).mp hD
  have hw (w : Word m) : signedVertex w ∈ Q m := by
    intro i
    change |(if w i then (1:ℝ) else -1) - 0| ≤ 1
    cases w i <;> norm_num
  choose f hf h using fun w => hu _ (hw w)
  have hi : Function.Injective f := by
    intro v w hh
    funext i
    rw [direction_sign hm' (by norm_num) (h v),direction_sign hm' (by norm_num) (h w),hh]
  obtain ⟨H,_,hH⟩ := Finset.exists_subset_card_eq
    (show m/2 ≤ (Finset.univ : Finset (Fin m)).card by simp; omega)
  have hx : halfTest H ∈ Q m := by
    intro i
    by_cases h : i ∈ H <;> simp [halfTest,h]
  obtain ⟨d,hd,hd'⟩ := hu _ hx
  have hn : d ∉ Finset.univ.image f := by
    intro hh
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hh
    exact two_steps_forbidden hm hH (h w) hd'
  have hs : insert d (Finset.univ.image f) ⊆ D := by
    apply Finset.insert_subset hd
    exact Finset.image_subset_iff.mpr fun i _ => hf i
  have hl := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hn,Finset.card_image_of_injective _ hi,he] at hl
  simpa [Word] using hl

end NearCube
