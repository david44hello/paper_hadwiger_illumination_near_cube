-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.FrameData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma frame_magnitude_bound {t δ : ℝ} {b c : Bool} {P : Prop} [Decidable P]
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hd' : δ < 1)
    (hn : |t - (if b then (1 : ℝ) else 0)| ≤ 1/2)
    (hw : b ≠ c → P ∧ δ/2 < |t - (if b then (1 : ℝ) else 0)|) :
    (if P then δ else 1) ≤ 2 * (if c then t else 1 - t) := by
  have ha : (if P then δ else 1) ≤ 1 := by
    split
    · exact hd'.le
    · exact le_rfl
  cases b <;> cases c
  · change |t - 0| ≤ 1/2 at hn
    change (if P then δ else 1) ≤ 2 * (1 - t)
    linarith only [ha, (abs_le.mp hn).2]
  · obtain ⟨hp, h⟩ := hw (by decide)
    change δ/2 < |t - 0| at h
    rw [sub_zero, abs_of_nonneg ht] at h
    change (if P then δ else 1) ≤ 2 * t
    rw [if_pos hp]
    linarith only [h]
  · obtain ⟨hp, h⟩ := hw (by decide)
    change δ/2 < |t - 1| at h
    rw [abs_of_nonpos (sub_nonpos.mpr ht')] at h
    change (if P then δ else 1) ≤ 2 * (1 - t)
    rw [if_pos hp]
    linarith only [h]
  · change |t - 1| ≤ 1/2 at hn
    change (if P then δ else 1) ≤ 2 * t
    linarith only [ha, (abs_le.mp hn).1]

private lemma frame_coordinate_le (q t a : ℝ) (c : Bool)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : a ≤ 2 * (if c then t else 1 - t)) :
    q * ((if c then (-1 : ℝ) else 1) * a) + |q| * a ≤
      4 * (max q 0 - q * t) := by
  rcases le_total 0 q with hq | hq
  · rw [max_eq_left hq, abs_of_nonneg hq]
    cases c
    · change a ≤ 2 * (1 - t) at ha
      change q * (1 * a) + q * a ≤ 4 * (q - q * t)
      linarith only [mul_le_mul_of_nonneg_left ha hq]
    · change q * (-1 * a) + q * a ≤ 4 * (q - q * t)
      linarith only [mul_le_mul_of_nonneg_left ht' hq]
  · rw [max_eq_right hq, abs_of_nonpos hq]
    cases c
    · change q * (1 * a) + (-q) * a ≤ 4 * (0 - q * t)
      linarith only [mul_nonpos_of_nonpos_of_nonneg hq ht]
    · change a ≤ 2 * t at ha
      change q * (-1 * a) + (-q) * a ≤ 4 * (0 - q * t)
      linarith only [mul_le_mul_of_nonneg_left ha (neg_nonneg.mpr hq)]

theorem frame_pairing {J : Finset (Fin n)} {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    {v : Word n} (hx : x ∈ unitCube n) (hn : nearby x v)
    (hw : ∀ i, v i ≠ w i → i ∈ J ∧ δ/2 < |x i - cubeCorner v i|)
    {u : Coords n} (hu : u ≠ 0)
    (hl : 0 < loss u x → 4 * loss u x < ∑ i ∈ Jᶜ, |u i|) :
    form u (light w J δ) < 0 := by
  let a : Fin n → ℝ := fun k => if k ∈ J then δ else 1
  have ha (k : Fin n) : 0 < a k := by
    change 0 < (if k ∈ J then δ else 1)
    split
    · exact hd
    · exact one_pos
  have hmass (k : Fin n) : 0 ≤ |u k| * a k :=
    mul_nonneg (abs_nonneg _) (ha k).le
  have hsum : form u (light w J δ) + (∑ k, |u k| * a k) ≤ 4 * loss u x := by
    rw [form_apply, loss, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro k _
    have ht : 0 ≤ x k ∧ x k ≤ 1 := hx k
    have hb : a k ≤ 2 * (if w k then x k else 1 - x k) :=
      frame_magnitude_bound (P := k ∈ J) (b := v k) (c := w k)
        ht.1 ht.2 hd' (hn k) (hw k)
    exact frame_coordinate_le (u k) (x k) (a k) (w k) ht.1 ht.2 hb
  rcases lt_or_ge 0 (loss u x) with hpos | hnonpos
  · have hcomp : (∑ k ∈ Jᶜ, |u k|) ≤ ∑ k, |u k| * a k := by
      calc
        (∑ k ∈ Jᶜ, |u k|) = ∑ k ∈ Jᶜ, |u k| * a k := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          have hk' : k ∉ J := Finset.mem_compl.mp hk
          simp [a, hk']
        _ ≤ ∑ k, |u k| * a k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun k _ _ => hmass k)
    linarith only [hsum, hl hpos, hcomp]
  · have hne : ∃ k, u k ≠ 0 := by
      by_contra! hall
      apply hu
      funext k
      exact hall k
    obtain ⟨k, hk⟩ := hne
    have hstrict : 0 < ∑ l, |u l| * a l := by
      refine Finset.sum_pos' (fun l _ => hmass l) ?_
      exact ⟨k, Finset.mem_univ _, mul_pos (abs_pos.mpr hk) (ha k)⟩
    linarith only [hsum, hnonpos, hstrict]

end NearCube
