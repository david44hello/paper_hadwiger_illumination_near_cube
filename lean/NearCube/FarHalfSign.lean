-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OppositeData
public import NearCube.FrameExpansion

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

def alignWord (u : Coords n) : Word n := fun i => decide (0 ≤ u i)

theorem aligned_abs (u : Coords n) (i : Fin n) :
    u i * signedVertex (alignWord u) i = |u i| := by
  by_cases h : 0 ≤ u i
  · simp [alignWord,signedVertex,h,abs_of_nonneg h]
  simp [alignWord,signedVertex,h,abs_of_neg (not_le.mp h)]

theorem row_aligned (u : Coords n) :
    form u (signedVertex (alignWord u)) = ∑ i, |u i| := by
  simp only [form_apply,aligned_abs]

def signExcess (u : Coords n) (v : Word n) : ℝ :=
  max (|form u (signedVertex v)| - 1/2) 0

theorem opposite_agreement (u : Coords n) (S : Finset (Fin n)) (v : Word n)
    (hv : v ∈ freeCube (alignWord u) Sᶜ) :
    2 * (∑ i ∈ S, |u i|) = form u (signedVertex v) +
      form u (signedVertex (opposite Sᶜ v)) := by
  rw [form_apply,form_apply,← Finset.sum_add_distrib,Finset.mul_sum]
  have he (i : Fin n) : u i * signedVertex v i + u i * signedVertex (opposite Sᶜ v) i =
      if i ∈ S then 2 * |u i| else 0 := by
    by_cases hi : i ∈ S
    · have hni : i ∉ Sᶜ := by simpa
      have heq := in_free_cube.mp hv i hni
      rw [if_pos hi,← aligned_abs u i,two_mul]
      simp [signedVertex,opposite_same _ _ hni,heq]
    have hc : i ∈ Sᶜ := Finset.mem_compl.mpr hi
    cases h : v i <;> simp [signedVertex,opposite_switch hc,h,hi]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp

theorem excess_pair (u : Coords n) (S : Finset (Fin n)) (v : Word n)
    (hv : v ∈ freeCube (alignWord u) Sᶜ) :
    2 * ((∑ i ∈ S, |u i|) - 1/2) ≤ signExcess u v + signExcess u (opposite Sᶜ v) := by
  have h (w : Word n) : form u (signedVertex w) - 1/2 ≤ signExcess u w :=
    (sub_le_sub_right (le_abs_self _) _).trans (le_max_left _ _)
  linarith only [opposite_agreement u S v hv,h v,h (opposite Sᶜ v)]

end NearCube
