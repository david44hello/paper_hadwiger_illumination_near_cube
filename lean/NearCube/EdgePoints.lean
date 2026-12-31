-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.EdgeChoice

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma row_signedVertex_apply (v : Word n) (l : Fin n) :
    signedVertex v l = (if v l then (1 : ℝ) else -1) := rfl

private lemma row_point_close (P : Representatives K r) (hK : K ⊆ Q n)
    (v s : Word n) (l : Fin n) (h : v l = s l) :
    |P.pts v l - 0.75*signedVertex s l| ≤ 0.25 := by
  have h₀ := (depth_in_cube hK (P.fixed v).1 v l).1
  have h₁ := (P.close v l).1
  simp only [depth, reflectAt, row_signedVertex_apply, h] at h₀ h₁ ⊢
  apply abs_le.mpr
  split_ifs at h₀ h₁ ⊢ <;> constructor <;> linarith only [h₀, h₁]

theorem row_points (P : Representatives K r) (hK : K ⊆ Q n)
    {D : ℝ} (hD : ∀ v, P.total i v ≤ D) (s : Word n) :
    ∃ y ∈ K, ∃ z ∈ K, 2-D ≤ y i - z i ∧
        ∀ l, l ≠ i → |y l - 0.75*signedVertex s l| ≤ 0.25 ∧
                        |z l - 0.75*signedVertex s l| ≤ 0.25 := by
  let w : Word n := Function.update s i true
  have hw : w i = true := by simp [w]
  have hf : flipAt w i i = false := by simp [flipAt, hw]
  refine ⟨P.pts w, (P.fixed w).1, P.pts (flipAt w i),
    (P.fixed (flipAt w i)).1, ?_, ?_⟩
  · have h := hD w
    simp [Representatives.total, Representatives.dep, depth, reflectAt,
      row_signedVertex_apply, hw, hf] at h
    linarith only [h]
  · intro l hl
    have hwl : w l = s l := by simp [w, hl]
    have hfl : flipAt w i l = s l := by simp [flipAt, hl, hwl]
    exact ⟨row_point_close P hK w s l hwl,
      row_point_close P hK (flipAt w i) s l hfl⟩

end NearCube
