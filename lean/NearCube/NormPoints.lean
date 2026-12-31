-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PatchData
public import NearCube.RowMass
public import NearCube.MassBudget

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K X : Set (Euc n)} {w : Word n} {i j : Fin n}
  {G : Finset (Word n)} {p : Word n → Euc n} {γ β η q : ℝ} {f : Coords n}

private lemma norm_points_error {x : Euc n}
    (h : 0 ≤ depth w x j ∧ depth w x j ≤ γ) :
    |(1 - γ / 2) * signedVertex w j - x j| ≤ γ / 2 := by
  have hs : signedVertex w j = 1 ∨ signedVertex w j = -1 := by
    change (if w j then (1 : ℝ) else -1) = 1 ∨
      (if w j then (1 : ℝ) else -1) = -1
    by_cases hb : w j = true <;> simp [hb]
  rcases h with ⟨h₀, h₁⟩
  change 0 ≤ 1 - signedVertex w j * x j at h₀
  change 1 - signedVertex w j * x j ≤ γ at h₁
  rcases hs with hs | hs <;>
    rw [hs] at h₀ h₁ ⊢ <;>
    apply abs_le.mpr <;>
    constructor <;> linarith

private lemma norm_points_form_off (u : Coords n) (hu : u i = 0) (x : Euc n) :
    form u x = ∑ j ∈ Finset.univ.erase i, u j * x j := by
  rw [form_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    hu, zero_mul, zero_add]

private lemma norm_points_lower {x : Euc n} (u : Coords n) (hu : u i = 0)
    (hv : β * offNorm i u ≤ form u (signedVertex w))
    (hc : 0 ≤ 1 - γ / 2)
    (hx : ∀ j, j ≠ i → 0 ≤ depth w x j ∧ depth w x j ≤ γ) :
    (β * (1 - γ / 2) - γ / 2) * offNorm i u ≤ form u x := by
  calc
    _ = (1 - γ / 2) * (β * offNorm i u) - γ / 2 * offNorm i u := by ring
    _ ≤ (1 - γ / 2) * form u (signedVertex w) - γ / 2 * offNorm i u :=
      sub_le_sub (mul_le_mul_of_nonneg_left hv hc) le_rfl
    _ ≤ form u x := by
      rw [norm_points_form_off u hu, norm_points_form_off u hu, offNorm,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro j hj
      have herr := norm_points_error (hx j (Finset.mem_erase.mp hj).1)
      have ht : u j * ((1 - γ / 2) * signedVertex w j - x j) ≤
          |u j| * (γ / 2) := by
        calc
          _ ≤ |u j * ((1 - γ / 2) * signedVertex w j - x j)| :=
            le_abs_self _
          _ ≤ |u j| * (γ / 2) := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left herr (abs_nonneg _)
      linarith only [ht]

theorem norm_points (ho : K ⊆ Q n) (hn : normsRows G i β)
    (hp : nearPoints K G p γ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (u : Coords n) (hu : u i = 0) :
    ∃ v ∈ pairs G i, (β*(1-γ/2)-γ/2)*offNorm i u ≤ form u (p v) ∧
      (β*(1-γ/2)-γ/2)*offNorm i u ≤ form u (p (flipAt v i)) := by
  obtain ⟨v, hv, hbound⟩ := hn u hu
  obtain ⟨hmem, _, hflip⟩ := pair_mem hv
  obtain ⟨hx, hdx⟩ := hp v hmem
  obtain ⟨hy, hdy⟩ := hp (flipAt v i) hflip
  have hc : 0 ≤ 1 - γ / 2 := by
    calc
      0 ≤ γ / 2 := by positivity
      _ ≤ 1 - γ / 2 := by linarith
  refine ⟨v, hv, ?_, ?_⟩
  · apply norm_points_lower u hu hbound hc
    intro j _
    exact ⟨(depth_in_cube ho hx v j).1, hdx j⟩
  · apply norm_points_lower u hu hbound hc
    intro j hj
    refine ⟨(depth_in_cube ho hy v j).1, ?_⟩
    rw [← equal_depth hj v (p (flipAt v i))]
    exact hdy j

end NearCube
