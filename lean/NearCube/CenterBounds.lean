-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Translation

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem center_bounds (hr : 0 ≤ r) (hin : box z r ⊆ K) (hout : K ⊆ Q n)
    (w : Word n) (l : Fin n) :
    r ≤ depth w z l ∧ depth w z l ≤ 2-r := by
  have hshift : ∀ t : ℝ, |t| ≤ r → |z l + t| ≤ 1 := by
    intro t ht
    let u : Euc n := WithLp.toLp 2 (fun k : Fin n => z k + t)
    have hu : u ∈ box z r := by
      intro k
      change |z k + t - z k| ≤ r
      rw [add_sub_cancel_left]
      exact ht
    have h := reflected_bound w (hout (hin hu)) l
    rw [reflected_abs] at h
    exact h
  have hp := (abs_le.mp (hshift r (by simp [abs_of_nonneg hr]))).2
  have hm := (abs_le.mp (hshift (-r) (by simp [abs_of_nonneg hr]))).1
  have hz : |z l| ≤ 1 - r := by
    apply abs_le.mpr
    constructor <;> linarith
  rw [← reflected_abs w z l] at hz
  obtain ⟨hlo, hhi⟩ := abs_le.mp hz
  unfold depth
  constructor <;> linarith

theorem unit_case (hin : box z 1 ⊆ K) (hout : K ⊆ Q n) : K = Q n := by
  have hz : z = 0 := by
    ext l
    obtain ⟨hlo, hhi⟩ :=
      center_bounds zero_le_one hin hout (fun _ => true) l
    unfold depth at hlo hhi
    have h : reflectAt (fun _ => true) z l = 0 := by
      linarith
    change (1 : ℝ) * z l = 0 at h
    rw [one_mul] at h
    exact h
  subst z
  exact Set.Subset.antisymm hout hin

end NearCube
